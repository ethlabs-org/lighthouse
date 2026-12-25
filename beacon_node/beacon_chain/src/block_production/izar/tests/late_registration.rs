//! Late registrations on chains that split before the upgrade to Izar: every state must resolve
//! validators by its own registry, in memory and after a restart.
use super::*;
use state_processing::{
    per_block_processing::{
        izar::process_validator_pq_registration_requests_izar,
        process_operations::process_withdrawal_requests,
    },
    state_advance::partial_state_advance,
};
use std::collections::HashMap;
use types::{
    Address, ChainSpec, DepositRequest, Epoch, ExecutionRequests, ExecutionRequestsIzar,
    RelativeEpoch, ValidatorPqRegistration, ValidatorPqRegistrationRequest, VrfRoot,
    WithdrawalRequest, compute_legacy_xmss_pubkey, legacy_deposit_xmss_pubkey,
};

const FORK_EPOCH: u64 = 4;
const FORK_SLOT: u64 = FORK_EPOCH * 8;
/// Registered at genesis. On branch B its owner replaces the registration too late.
const REPLACED: usize = 29;
/// These two do not register before the upgrade.
const UNREGISTERED: usize = 30;

/// The XMSS keys by their names in the registry.
type Keys = HashMap<PublicKeyBytes, xmss::XmssSecretKey>;

fn address(index: usize) -> Address {
    Address::repeat_byte(index as u8 + 1)
}

/// The key with this number: that of the validator with the index, or a new one.
fn secret_key(number: usize) -> xmss::XmssSecretKey {
    xmss::XmssSecretKey::from_seed_pruned(&[number as u8 + 1; 32], 0..=1).unwrap()
}

fn key(number: usize) -> PublicKeyBytes {
    xmss_deposit_pubkey(&secret_key(number).public_key())
}

fn vrf_root() -> VrfRoot {
    compute_vrf_proof_root(&vrf_proof(Slot::new(1)), Slot::new(1)).unwrap()
}

fn pq_data(number: usize) -> ssz_types::FixedVector<u8, typenum::U80> {
    let mut pq_data = secret_key(number).public_key().as_bytes().to_vec();
    pq_data.extend_from_slice(vrf_root().as_slice());
    ssz_types::FixedVector::new(pq_data).unwrap()
}

fn bls_pubkey(index: usize) -> PublicKeyBytes {
    types::test_utils::generate_deterministic_keypair(index)
        .pk
        .into()
}

fn legacy_key(index: usize) -> PublicKeyBytes {
    xmss_deposit_pubkey(&compute_legacy_xmss_pubkey(&bls_pubkey(index)))
}

/// A request of the owner of validator `index` to register the key with this number.
fn registration(index: usize, number: usize) -> ValidatorPqRegistrationRequest {
    ValidatorPqRegistrationRequest {
        source_address: address(index),
        validator_pubkey: bls_pubkey(index),
        pq_data: pq_data(number),
        sweep_threshold: 32,
    }
}

/// A deposit for a new validator, with the key that the upgrade gives it.
fn deposit(number: usize) -> (DepositRequest, PublicKeyBytes) {
    let mut withdrawal_credentials = Hash256::ZERO;
    withdrawal_credentials[0] = 1;
    withdrawal_credentials[12..].copy_from_slice(address(number).as_slice());
    let pubkey = bls_pubkey(number);
    let request = DepositRequest {
        pubkey,
        withdrawal_credentials,
        amount: 32_000_000_000,
        signature: bls::SignatureBytes::empty(),
        index: number as u64,
    };
    let key = legacy_deposit_xmss_pubkey(&pubkey, &withdrawal_credentials);
    (request, xmss_deposit_pubkey(&key))
}

/// Let the next payload of `node` carry these requests.
fn set_requests(
    node: &H,
    deposits: Vec<DepositRequest>,
    registrations: Vec<ValidatorPqRegistrationRequest>,
) {
    node.execution_block_generator()
        .set_next_execution_requests(ExecutionRequests::Izar(ExecutionRequestsIzar {
            deposits: deposits.try_into().unwrap(),
            validator_pq_registrations: registrations.try_into().unwrap(),
            ..Default::default()
        }));
}

/// A Heze state in which every validator but the last two registered its key.
fn heze_genesis() -> (Arc<ChainSpec>, BeaconState<E>) {
    let mut spec = ForkName::Heze.make_genesis_spec(E::default_spec());
    spec.izar_fork_epoch = Some(Epoch::new(FORK_EPOCH));
    spec.core_size = 32;
    spec.orbit_size = 16;
    let spec = Arc::new(spec);
    let mut state = H::builder(E::default())
        .spec(spec.clone())
        .deterministic_keypairs(VALIDATORS)
        .fresh_ephemeral_store()
        .mock_execution_layer()
        .build()
        .get_current_state();
    for index in 0..VALIDATORS {
        let credentials = &mut state
            .get_validator_mut(index)
            .unwrap()
            .withdrawal_credentials;
        *credentials = Hash256::ZERO;
        credentials[0] = 2;
        credentials[12..].copy_from_slice(address(index).as_slice());
        if index < UNREGISTERED {
            state
                .validator_pq_registrations_mut()
                .unwrap()
                .push(ValidatorPqRegistration {
                    validator_index: index as u64,
                    pq_data: pq_data(index),
                    target_index: index as u64,
                    sweep_threshold: 32,
                    slot: Slot::new(0),
                })
                .unwrap();
        }
    }
    *state.genesis_validators_root_mut() = state.update_validators_tree_hash_cache().unwrap();
    (spec, state)
}

fn node(spec: &Arc<ChainSpec>, genesis_state: &BeaconState<E>) -> H {
    H::builder(E::default())
        .spec(spec.clone())
        .deterministic_keypairs(VALIDATORS)
        .node_custody_type(crate::custody_context::NodeCustodyType::Supernode)
        // Other nodes sync finalized blocks from this one.
        .store_config(store::StoreConfig {
            prune_payloads: false,
            ..Default::default()
        })
        .genesis_state_ephemeral_store(genesis_state.clone())
        .mock_execution_layer()
        .build()
}

/// Extend the Heze chain of `node` by a block with all attestations in each slot.
async fn extend_heze(node: &H, slots: std::ops::RangeInclusive<u64>) {
    let slots = slots.map(Slot::new).collect::<Vec<_>>();
    let validators = node.get_all_validators();
    Box::pin(node.add_attested_blocks_at_slots(node.get_current_state(), &slots, &validators))
        .await;
}

/// The blocks at `slots` of `harness`, with their envelopes, as range sync gets them.
fn range_sync_blocks(
    harness: &H,
    slots: std::ops::RangeInclusive<u64>,
) -> Vec<crate::block_verification_types::RangeSyncBlock<E>> {
    slots
        .filter_map(|slot| {
            let root = harness
                .chain
                .block_root_at_slot(Slot::new(slot), crate::WhenSlotSkipped::None)
                .unwrap()?;
            let block = harness.chain.store.get_full_block(&root).unwrap().unwrap();
            Some(harness.build_range_sync_block_from_store_blobs(Some(root), Arc::new(block)))
        })
        .collect()
}

/// Give `node` the blocks of `source` at these slots by range sync.
async fn sync(node: &H, source: &H, slots: std::ops::RangeInclusive<u64>) {
    if node.get_current_slot() < *slots.end() {
        node.set_current_slot(Slot::new(*slots.end()));
    }
    let segment = range_sync_blocks(source, slots);
    let result = Box::pin(
        node.chain
            .process_chain_segment(segment, crate::NotifyExecutionLayer::Yes),
    )
    .await;
    if let crate::ChainSegmentResult::Failed { error, .. } = result {
        panic!("range sync failed: {error:?}");
    }
    node.chain.recompute_head_at_current_slot().await;
}

/// Propose a block at `slot` on the head of `node` and import it with its payload.
async fn propose(node: &H, keys: &Keys, slot: Slot) -> Hash256 {
    use crate::{NotifyExecutionLayer, payload_envelope_verification::EnvelopeSource};
    use types::BlockImportSource;

    node.set_current_slot(slot);
    let spec = &node.spec;
    let head = node.chain.canonical_head.cached_head();
    let parent_root = head.head_block_root();
    let parent_envelope = node
        .chain
        .store
        .get_payload_envelope_summary(&parent_root)
        .unwrap()
        .map(Arc::new);
    let mut pre = node.get_current_state();
    complete_state_advance(&mut pre, None, slot, None, spec).unwrap();
    pre.build_caches(spec).unwrap();
    let (block, _, _, _, Some((envelope, _, _)), _) = node
        .chain
        .produce_block_on_state_gloas(
            pre.clone(),
            None,
            parent_root,
            head.head_payload_status(),
            parent_envelope,
            slot,
            vrf_proof(slot),
            GraffitiSettings::new(None, None),
            ProduceBlockVerification::VerifyRandao,
            eth2::types::BuilderConfig::empty(),
        )
        .await
        .unwrap()
    else {
        panic!("missing local envelope")
    };
    let proposer = pre
        .get_validator(block.to_ref().proposer_index() as usize)
        .unwrap();
    let secret_key = &keys[&proposer.pubkey];
    let domain = |domain| {
        spec.get_domain(
            pre.current_epoch(),
            domain,
            &pre.fork(),
            pre.genesis_validators_root(),
        )
    };
    let root = block.signing_root(domain(Domain::BeaconProposer));
    let block =
        SignedBeaconBlock::from_block_izar(block, xmss_sign(secret_key, root, 0).unwrap()).unwrap();
    let ExecutionPayloadEnvelope::Izar(message) = Arc::unwrap_or_clone(envelope) else {
        panic!("wrong fork")
    };
    let root = message.signing_root(domain(Domain::BeaconBuilder));
    let envelope = SignedExecutionPayloadEnvelope::Izar(SignedExecutionPayloadEnvelopeIzar {
        message,
        signature: xmss_sign(secret_key, root, 0).unwrap(),
    });

    let block = Arc::new(block);
    let block_root = block.canonical_root();
    let verified = Box::pin(node.chain.verify_block_for_gossip(block.clone()))
        .await
        .unwrap();
    Box::pin(node.chain.process_block(
        block_root,
        verified,
        NotifyExecutionLayer::Yes,
        BlockImportSource::Gossip,
        || Ok(()),
    ))
    .await
    .unwrap();
    node.process_gossip_columns(&block, None).await;
    let verified = Box::pin(
        node.chain
            .verify_envelope_for_gossip(Arc::new(envelope), EnvelopeSource::Gossip),
    )
    .await
    .unwrap();
    Box::pin(node.chain.process_execution_payload_envelope(
        block_root,
        verified,
        NotifyExecutionLayer::Yes,
        BlockImportSource::Gossip,
        || Ok(()),
    ))
    .await
    .unwrap();
    node.chain.recompute_head_at_current_slot().await;
    assert_eq!(node.head_block_root(), block_root);
    block_root
}

/// Every validator attests in `epoch`, and the only block of the epoch is at its last slot.
async fn attested_epoch(node: &H, keys: &Keys, epoch: u64) {
    let last_slot = Epoch::new(epoch).end_slot(E::slots_per_epoch());
    for slot in Epoch::new(epoch).slot_iter(E::slots_per_epoch()) {
        if slot < last_slot {
            attest(node, |key| &keys[key], slot);
        }
    }
    propose(node, keys, last_slot).await;
}

/// Load the state from the database, as a node does that has restarted or has evicted it.
fn load_from_disk(node: &H, state_root: Hash256) -> BeaconState<E> {
    let store = &node.chain.store;
    let cached_roots = store.state_cache.lock().state_roots();
    for cached_root in cached_roots {
        store.state_cache.lock().delete_state(&cached_root);
    }
    let mut state = store.get_hot_state(&state_root, false).unwrap().unwrap();
    assert_eq!(state.canonical_root().unwrap(), state_root);
    // The committees are those of this state too, not of the finalized state.
    for relative_epoch in [
        RelativeEpoch::Previous,
        RelativeEpoch::Current,
        RelativeEpoch::Next,
    ] {
        state
            .build_committee_cache(relative_epoch, &node.spec)
            .unwrap();
        let epoch = relative_epoch.into_epoch(state.current_epoch());
        assert_eq!(
            state.committee_cache(relative_epoch).unwrap(),
            &state.initialize_committee_cache(epoch, &node.spec).unwrap()
        );
    }
    state
}

/// Check that every lookup in `state` gives `indices`, whatever the head of `node` is.
fn assert_indices(node: &H, state: &BeaconState<E>, indices: &[(PublicKeyBytes, Option<usize>)]) {
    let mut state = state.clone();
    for (key, index) in indices {
        assert_eq!(state.get_validator_index(key).unwrap(), *index);
        assert_eq!(node.chain.validator_index_for_state(&state, key), *index);
    }
    // No other validator has the name of another state.
    for (index, validator) in state.clone().validators().iter().enumerate() {
        assert_eq!(
            state.get_validator_index(&validator.pubkey).unwrap(),
            Some(index)
        );
    }
}

/// The states of two branches that split in the last epoch before the upgrade, with different
/// leftover deposits, and with a registration that counts on branch A only.
struct Branches {
    keys: Keys,
    a: H,
    b: H,
    /// The last common block.
    split_slot: u64,
}

async fn two_branches() -> Branches {
    let (spec, genesis_state) = heze_genesis();
    let keys = (0..VALIDATORS + 2)
        .map(|number| (key(number), secret_key(number)))
        .collect::<Keys>();
    let a = node(&spec, &genesis_state);
    let b = node(&spec, &genesis_state);
    let split_slot = FORK_SLOT - 3;
    extend_heze(&a, 1..=split_slot).await;
    // The same blocks again, so that the execution layer of B knows their payloads.
    extend_heze(&b, 1..=split_slot).await;
    assert_eq!(a.head_block_root(), b.head_block_root());

    // The requests of the payload at the next slot are applied by the block after it.
    set_requests(&a, vec![deposit(40).0], vec![]);
    extend_heze(&a, split_slot + 1..=FORK_SLOT - 1).await;
    set_requests(
        &b,
        vec![deposit(41).0, deposit(42).0],
        vec![registration(REPLACED, REPLACED)],
    );
    extend_heze(&b, split_slot + 1..=FORK_SLOT - 1).await;
    Branches {
        keys,
        a,
        b,
        split_slot,
    }
}

/// Two nodes with these branches, which then sync and restart.
#[tokio::test]
async fn late_registrations_on_two_branches() {
    let Branches {
        keys,
        a,
        b,
        split_slot,
    } = two_branches().await;
    let heze_state_a = a.get_current_state();
    propose(&a, &keys, Slot::new(FORK_SLOT)).await;
    let head_a = a.chain.head_snapshot();
    let state_a = &head_a.beacon_state;
    // Another block, so that A does not only have one Izar state.
    let root_a = propose(&a, &keys, Slot::new(FORK_SLOT + 1)).await;

    // The owner of validator 29 registers the same key again on B, and that of 30 a new one.
    let first_epoch_end = FORK_SLOT + 7;
    for slot in FORK_SLOT..first_epoch_end - 1 {
        attest(&b, |key| &keys[key], Slot::new(slot));
    }
    set_requests(
        &b,
        vec![],
        vec![
            registration(REPLACED, REPLACED),
            registration(UNREGISTERED, 32),
            // The key is taken, and validator 31 keeps its balance.
            registration(UNREGISTERED + 1, 32),
        ],
    );
    propose(&b, &keys, Slot::new(first_epoch_end - 1)).await;
    propose(&b, &keys, Slot::new(first_epoch_end)).await;
    let head_b = b.chain.head_snapshot();
    let state_b = &head_b.beacon_state;
    let pending = state_b.pending_deposits().unwrap();
    assert_eq!(
        pending.iter().map(|d| d.pubkey).collect::<Vec<_>>(),
        [key(REPLACED), key(32)]
    );
    assert_eq!(state_b.get_balance(REPLACED).unwrap(), 0);
    assert_eq!(state_b.get_balance(UNREGISTERED).unwrap(), 0);
    assert!(state_b.get_balance(UNREGISTERED + 1).unwrap() >= 32_000_000_000);

    // Index 32 has another key on each branch, and the key of validator 29 is only on A.
    let on_a = [
        (key(REPLACED), Some(REPLACED)),
        (legacy_key(REPLACED), None),
        (deposit(40).1, Some(32)),
        (deposit(41).1, None),
        (deposit(42).1, None),
        (bls_pubkey(0), None),
    ];
    let on_b = [
        (key(REPLACED), None),
        (legacy_key(REPLACED), Some(REPLACED)),
        (deposit(40).1, None),
        (deposit(41).1, Some(32)),
        (deposit(42).1, Some(33)),
        (bls_pubkey(0), None),
    ];
    assert_indices(&a, state_a, &on_a);
    assert_indices(&b, state_b, &on_b);

    // Node A gets branch B, which has more votes.
    assert_eq!(a.head_block_root(), root_a);
    sync(&a, &b, split_slot + 1..=first_epoch_end).await;
    assert_eq!(a.head_block_root(), b.head_block_root());
    let state_root_a = head_a.beacon_block.state_root();
    let state_root_b = head_b.beacon_block.state_root();
    let check_both = |node: &H| {
        // The finalized state that loaded states are rebased on is from before the upgrade.
        assert!(node.finalized_checkpoint().epoch < FORK_EPOCH);
        assert_indices(node, &load_from_disk(node, state_root_a), &on_a);
        assert_indices(node, &load_from_disk(node, state_root_b), &on_b);
        assert_indices(node, state_a, &on_a);
        assert_indices(node, state_b, &on_b);
        assert_shared_caches(node, head_a.beacon_block_root, state_a);
        assert_shared_caches(node, head_b.beacon_block_root, state_b);
    };
    check_both(&a);

    // The node restarts.
    a.chain.persist_fork_choice().unwrap();
    a.chain.persist_op_pool().unwrap();
    let store = a.chain.store.clone();
    let slot_clock = a.chain.slot_clock.clone();
    drop(a);
    let a = H::builder(E::default())
        .spec(b.spec.clone())
        .deterministic_keypairs(VALIDATORS)
        .node_custody_type(crate::custody_context::NodeCustodyType::Supernode)
        .resumed_ephemeral_store(store)
        .mock_execution_layer()
        .testing_slot_clock(slot_clock)
        .build();
    assert_eq!(a.head_block_root(), b.head_block_root());
    check_both(&a);

    // Nobody returns until the registrations are finalized. Then both do, in order, at the
    // indices after those of the leftover deposits.
    let returned = |node: &H| {
        let state = node.get_current_state();
        state.validators().len() > 34
    };
    let mut epoch = FORK_EPOCH + 1;
    while !returned(&b) {
        assert!(b.finalized_checkpoint().epoch <= FORK_EPOCH + 1);
        attested_epoch(&b, &keys, epoch).await;
        epoch += 1;
        assert!(epoch < FORK_EPOCH + 6, "the registrations are not applied");
    }
    let on_b = [
        (key(REPLACED), Some(34)),
        (legacy_key(REPLACED), Some(REPLACED)),
        (deposit(41).1, Some(32)),
        (deposit(42).1, Some(33)),
        (key(32), Some(35)),
        (legacy_key(UNREGISTERED), Some(UNREGISTERED)),
    ];
    let state_with_new_validators = b.get_current_state();
    assert_indices(&b, &state_with_new_validators, &on_b);
    // Until the new validators are finalized, active and vote.
    while !b
        .get_current_state()
        .get_active_validator_indices(b.get_current_state().current_epoch(), &b.spec)
        .unwrap()
        .contains(&35)
    {
        attested_epoch(&b, &keys, epoch).await;
        epoch += 1;
        assert!(epoch < FORK_EPOCH + 14, "the validators are not activated");
    }
    attested_epoch(&b, &keys, epoch).await;
    let head_slot = b.chain.head_snapshot().beacon_block.slot().as_u64();
    let state = b.get_current_state();
    assert_indices(&b, &state, &on_b);
    for index in [34, 35] {
        let participation = state.current_epoch_participation().unwrap();
        let has_voted = participation.get(index).unwrap().into_u8() != 0;
        let attesting_set = state.get_attesting_set(state.current_epoch()).unwrap();
        assert!(attesting_set.contains(index as u64));
        assert!(has_voted, "validator {index} has not voted");
    }

    // The node upgrades branch A twice, now that branch B is finalized with the key of validator 29
    // at index 34 and a leftover deposit at index 32.
    assert!(b.finalized_checkpoint().epoch > FORK_EPOCH);
    for _ in 0..2 {
        let mut upgraded = heze_state_a.clone();
        let fork_slot = Slot::new(FORK_SLOT);
        complete_state_advance(&mut upgraded, None, fork_slot, None, &b.spec).unwrap();
        assert_indices(&b, &upgraded, &on_a);
        assert_indices(&b, state_a, &on_a);
    }
    // A state takes nothing over from a finalized state of the other branch.
    for (mut state, finalized, indices) in [
        (state.clone(), state_a, on_b.as_slice()),
        (state_a.clone(), &state, on_a.as_slice()),
    ] {
        state.drop_pubkey_cache();
        state.rebase_on(finalized, &b.spec).unwrap();
        assert_indices(&b, &state, indices);
    }
    // B still has the key at its own index, and refuses it to validator 31.
    let state_root = b.chain.head_beacon_block().state_root();
    for mut state in [state.clone(), load_from_disk(&b, state_root)] {
        assert_indices(&b, &state, &on_b);
        let pending = state.pending_deposits().unwrap().len();
        process_validator_pq_registration_requests_izar(
            &mut state,
            &[registration(UNREGISTERED + 1, REPLACED)],
            &b.spec,
        )
        .unwrap();
        assert_eq!(state.pending_deposits().unwrap().len(), pending);
    }

    // The restarted node follows.
    sync(&a, &b, first_epoch_end + 1..=head_slot).await;
    assert_eq!(a.head_block_root(), b.head_block_root());
    assert_indices(&a, &a.get_current_state(), &on_b);
}

/// The state of the first Izar slots is the same for a block, for the head's checkpoint
/// state, for a state from the database and for one that was upgraded before.
#[tokio::test]
async fn one_heze_state_always_upgrades_to_the_same_state() {
    let Branches { b, .. } = two_branches().await;
    let head = b.chain.head_snapshot();
    let state_root = head.beacon_block.state_root();
    let fork_slot = Slot::new(FORK_SLOT);
    let advance = |mut state: BeaconState<E>, slot: Slot| {
        complete_state_advance(&mut state, None, slot, None, &b.spec).unwrap();
        state
    };
    let root = |state: &BeaconState<E>| state.clone().canonical_root().unwrap();

    let warm = advance(head.beacon_state.clone(), fork_slot);
    let expected = root(&warm);
    assert_eq!(warm.validators().len(), 34);
    // Again, from the same state, from the database, and without the other caches.
    let mut cold = load_from_disk(&b, state_root);
    assert_eq!(root(&advance(cold.clone(), fork_slot)), expected);
    cold.drop_all_caches().unwrap();
    cold.build_slashings_cache().unwrap();
    assert_eq!(root(&advance(cold, fork_slot)), expected);
    assert_eq!(
        root(&advance(head.beacon_state.clone(), fork_slot)),
        expected
    );

    // Nor do the shared caches give the committees that the Heze state has for the fork epoch.
    let committees = |state: &BeaconState<E>| {
        let fork_epoch = Epoch::new(FORK_EPOCH);
        state
            .initialize_committee_cache(fork_epoch, &b.spec)
            .unwrap()
    };
    assert_ne!(committees(&head.beacon_state), committees(&warm));
    assert_shared_caches(&b, head.beacon_block_root, &warm);

    // The checkpoint state that gossip uses, also once it is in the database.
    let checkpoint_root = || {
        crate::izar_head_state::with_izar_head_state(
            &b.chain.canonical_head,
            &b.chain.store,
            b.chain.builder_onboarding_cache.as_deref(),
            &b.spec,
            |state| root(state),
        )
        .unwrap()
    };
    assert_eq!(checkpoint_root(), expected);
    assert_eq!(checkpoint_root(), expected);
    let stored = load_from_disk(&b, expected);

    // The same exits in the first Izar epoch give the same exit epochs: the churn is a fraction of
    // the stake that attests in Izar, not of the stake that was active in Heze.
    let mut exit_spec = ChainSpec::clone(&b.spec);
    exit_spec.shard_committee_period = 0;
    exit_spec.min_per_epoch_churn_limit_electra = exit_spec.effective_balance_increment;
    exit_spec.churn_limit_quotient_gloas = 8;
    let exit_validators = |mut state: BeaconState<E>| {
        let requests = (0..8)
            .map(|index| WithdrawalRequest {
                source_address: address(index),
                validator_pubkey: key(index),
                amount: exit_spec.full_exit_request_amount,
            })
            .collect::<Vec<_>>();
        state.build_caches(&exit_spec).unwrap();
        process_withdrawal_requests(&mut state, &requests, &exit_spec).unwrap();
        let exit_epochs = (0..8)
            .map(|index| state.get_validator(index).unwrap().exit_epoch)
            .collect::<Vec<_>>();
        (exit_epochs, root(&state))
    };
    let exits = exit_validators(warm.clone());
    assert!(exits.0[0] < exits.0[7] && exits.0[7] < exit_spec.far_future_epoch);
    assert_eq!(exit_validators(stored.clone()), exits);
    let mut with_heze_stake = warm.clone();
    let heze_stake = head.beacon_state.get_total_active_balance().unwrap();
    with_heze_stake.set_total_active_balance(warm.current_epoch(), heze_stake, &exit_spec);
    assert_ne!(exit_validators(with_heze_stake), exits);

    // A first block after skipped slots builds on the checkpoint state or on the Heze state.
    let later_slot = fork_slot + 3;
    let later = root(&advance(head.beacon_state.clone(), later_slot));
    assert_eq!(root(&advance(stored, later_slot)), later);
    assert_eq!(root(&advance(warm.clone(), later_slot)), later);

    // An advance without state roots gives another state, but the same registry and duties.
    let mut partial = head.beacon_state.clone();
    partial_state_advance(&mut partial, Some(state_root), later_slot, None, &b.spec).unwrap();
    let full = advance(head.beacon_state.clone(), later_slot);
    assert!(partial.validators().iter().eq(full.validators().iter()));
    assert_eq!(
        partial.proposer_lookahead().unwrap(),
        full.proposer_lookahead().unwrap()
    );
    assert_eq!(
        partial.get_attesting_set(warm.current_epoch()).unwrap(),
        full.get_attesting_set(warm.current_epoch()).unwrap()
    );
}
