//! Compare the three duties endpoints with the Izar registry and assigned committees.
use beacon_chain::{
    ChainSegmentResult, NotifyExecutionLayer, WhenSlotSkipped,
    custody_context::NodeCustodyType,
    test_utils::{BeaconChainHarness, EphemeralHarnessType, HARNESS_GENESIS_TIME},
};
use fork_choice::AttestationFromBlock;
use ssz_types::FixedVector;
use state_processing::per_epoch_processing::izar::initialize_attesting_sets;
use std::{collections::HashSet, sync::Arc};
use types::{
    Address, AttestationData, BeaconState, Checkpoint, Epoch, EthSpec, ExecutionRequests,
    ExecutionRequestsIzar, ForkName, Hash256, IndexedAttestation, IndexedAttestationIzar,
    MinimalEthSpec, RelativeEpoch, Slot, ValidatorPqRegistration, ValidatorPqRegistrationRequest,
    VrfProof, VrfRoot, XmssPublicKey, compute_vrf_proof_root,
    test_utils::izar::empty_izar_state_bytes, xmss_deposit_pubkey, xmss_sign,
};
use xmss::XmssSecretKey;

#[tokio::test]
async fn izar_duties_match_registry_and_assignments() {
    let mut spec = ForkName::Izar.make_genesis_spec(E::default_spec());
    spec.core_size = 16;
    spec.orbit_size = 16;
    let epoch = E::genesis_epoch();
    let mut state = BeaconState::<E>::from_ssz_bytes(&empty_izar_state_bytes(), &spec).unwrap();
    for seed in 1..=48 {
        let index = state
            .add_izar_validator_to_registry(
                &XmssPublicKey::from([seed; 40]),
                VrfRoot::ZERO,
                Hash256::ZERO,
                32_000_000_000,
                &spec,
            )
            .unwrap();
        let validator = state.get_validator_mut(index).unwrap();
        validator.activation_epoch = epoch;
        validator.activation_eligibility_epoch = epoch;
    }
    *state.fork_mut() = spec.fork_at_epoch(epoch);
    *state.genesis_time_mut() = HARNESS_GENESIS_TIME;
    *state.genesis_validators_root_mut() = state.update_validators_tree_hash_cache().unwrap();
    initialize_attesting_sets(&mut state, &spec).unwrap();
    state
        .build_committee_cache(RelativeEpoch::Current, &spec)
        .unwrap();
    let proposers = state.compute_beacon_proposer_indices(epoch, &spec).unwrap();
    for (i, &proposer) in proposers.iter().enumerate() {
        *state.proposer_lookahead_mut().unwrap().get_mut(i).unwrap() = proposer as u64;
        let ptc = state
            .compute_ptc_with_cache(
                Slot::new(i as u64),
                state.committee_cache(RelativeEpoch::Current).unwrap(),
                &[32_000_000_000; 48],
                &spec,
            )
            .unwrap();
        let entry = state
            .ptc_window_izar_mut()
            .unwrap()
            .get_mut(E::slots_per_epoch() as usize + i)
            .unwrap();
        for (index, member) in entry.iter_mut().zip(ptc.0) {
            *index = member as u64;
        }
    }
    state.latest_block_header_mut().body_root =
        state_processing::genesis::genesis_block(&state, &spec)
            .unwrap()
            .body_root();
    let harness = BeaconChainHarness::<EphemeralHarnessType<E>>::builder(E::default())
        .spec(spec.clone().into())
        .deterministic_keypairs(48)
        .genesis_state_ephemeral_store(state)
        .mock_execution_layer()
        .build();
    let chain = &harness.chain;
    let state = harness.get_current_state();
    let indices = (0..48).collect::<Vec<_>>();
    let proposer_duties = crate::proposer_duties::proposer_duties_v2(epoch, chain).unwrap();
    assert!(!proposer_duties.data.is_empty());
    for duty in proposer_duties.data {
        let i = proposers[duty.slot.as_usize()];
        assert_eq!(duty.validator_index, i as u64);
        assert_eq!(duty.pubkey, state.get_validator(i).unwrap().pubkey);
    }
    let attesters = crate::attester_duties::attester_duties(epoch, &indices, chain).unwrap();
    assert_eq!(attesters.data.len(), 32);
    for duty in attesters.data {
        let committee = state
            .get_beacon_committee(duty.slot, duty.committee_index)
            .unwrap();
        let i = committee.committee[duty.validator_committee_index as usize];
        assert_eq!(duty.validator_index, i as u64);
        assert_eq!(duty.pubkey, state.get_validator(i).unwrap().pubkey);
    }
    let ptc = crate::ptc_duties::ptc_duties(epoch, &indices, chain).unwrap();
    assert!(!ptc.data.is_empty());
    for duty in ptc.data {
        let i = duty.validator_index as usize;
        assert_eq!(
            state.get_ptc_assignment(i, epoch, &spec).unwrap(),
            Some(duty.slot)
        );
        assert_eq!(duty.pubkey, state.get_validator(i).unwrap().pubkey);
    }
}

type E = MinimalEthSpec;
type Harness = BeaconChainHarness<EphemeralHarnessType<E>>;
const VALIDATORS: usize = 32;

fn secret_key(seed: u8) -> XmssSecretKey {
    XmssSecretKey::from_seed_pruned(&[seed; 32], 0..=0).unwrap()
}

/// Check that each duty of this epoch and the next has the public key that the head state holds at
/// the index of the validator. Returns the indices of the attesters.
fn check_duties(harness: &Harness) -> HashSet<u64> {
    let chain = &harness.chain;
    let state = harness.get_current_state();
    let indices = (0..state.validators().len() as u64).collect::<Vec<_>>();
    let mut attesters = HashSet::new();
    for epoch in [state.current_epoch(), state.current_epoch() + 1] {
        let proposer_duties = crate::proposer_duties::proposer_duties_v2(epoch, chain).unwrap();
        let attester_duties =
            crate::attester_duties::attester_duties(epoch, &indices, chain).unwrap();
        let ptc_duties = crate::ptc_duties::ptc_duties(epoch, &indices, chain).unwrap();
        attesters.extend(attester_duties.data.iter().map(|duty| duty.validator_index));
        let proposers = proposer_duties.data.iter();
        let keys = [
            proposers
                .map(|duty| (duty.validator_index, duty.pubkey))
                .collect::<Vec<_>>(),
            attester_duties
                .data
                .iter()
                .map(|duty| (duty.validator_index, duty.pubkey))
                .collect(),
            ptc_duties
                .data
                .iter()
                .map(|duty| (duty.validator_index, duty.pubkey))
                .collect(),
        ];
        for keys in keys {
            assert!(!keys.is_empty());
            for (index, pubkey) in keys {
                assert_eq!(pubkey, state.get_validator(index as usize).unwrap().pubkey);
            }
        }
    }
    attesters
}

/// Two branches split before the upgrade. On branch A the registration of a validator counts, and
/// on branch B its owner replaced it too late. The duties must follow the head from A to B.
#[tokio::test]
async fn duties_have_the_keys_of_the_head_across_a_reorg() {
    const REPLACED: usize = 29;
    let fork_slot = Slot::new(E::slots_per_epoch());
    let mut spec = ForkName::Heze.make_genesis_spec(E::default_spec());
    spec.izar_fork_epoch = Some(Epoch::new(1));
    spec.core_size = VALIDATORS as u64;
    spec.orbit_size = 16;
    let spec = Arc::new(spec);
    let builder = || {
        Harness::builder(E::default())
            .spec(spec.clone())
            .deterministic_keypairs(VALIDATORS)
            .node_custody_type(NodeCustodyType::Supernode)
    };

    // The only VRF proof that the test needs is that of the first Izar slot.
    let vrf_root = compute_vrf_proof_root(&VrfProof::default(), fork_slot).unwrap();
    let pq_data = |seed: u8| {
        let mut pq_data = secret_key(seed).public_key().as_bytes().to_vec();
        pq_data.extend_from_slice(vrf_root.as_slice());
        FixedVector::new(pq_data).unwrap()
    };
    let owner = Address::repeat_byte(1);
    let mut genesis_state = builder()
        .fresh_ephemeral_store()
        .mock_execution_layer()
        .build()
        .get_current_state();
    let bls_pubkey = genesis_state.get_validator(REPLACED).unwrap().pubkey;
    for index in 0..VALIDATORS {
        let credentials = &mut genesis_state
            .get_validator_mut(index)
            .unwrap()
            .withdrawal_credentials;
        *credentials = Hash256::ZERO;
        credentials[0] = 2;
        credentials[12..].copy_from_slice(owner.as_slice());
        genesis_state
            .validator_pq_registrations_mut()
            .unwrap()
            .push(ValidatorPqRegistration {
                validator_index: index as u64,
                pq_data: pq_data(index as u8 + 1),
                target_index: index as u64,
                sweep_threshold: 32,
                slot: Slot::new(0),
            })
            .unwrap();
    }
    *genesis_state.genesis_validators_root_mut() =
        genesis_state.update_validators_tree_hash_cache().unwrap();
    let node = || {
        builder()
            .genesis_state_ephemeral_store(genesis_state.clone())
            .mock_execution_layer()
            .build()
    };
    let (a, b) = (node(), node());

    b.execution_block_generator()
        .set_next_execution_requests(ExecutionRequests::Izar(ExecutionRequestsIzar {
            validator_pq_registrations: vec![ValidatorPqRegistrationRequest {
                source_address: owner,
                validator_pubkey: bls_pubkey,
                pq_data: pq_data(100),
                sweep_threshold: 32,
            }]
            .try_into()
            .unwrap(),
            ..Default::default()
        }));
    let slots = (1..fork_slot.as_u64()).map(Slot::new).collect::<Vec<_>>();
    for node in [&a, &b] {
        let state = node.get_current_state();
        Box::pin(node.add_attested_blocks_at_slots(state, &slots, &[])).await;
        node.propose_izar_block(fork_slot, VrfProof::default(), |name, root| {
            let seed = (1..=VALIDATORS as u8)
                .find(|seed| xmss_deposit_pubkey(&secret_key(*seed).public_key()) == *name)
                .unwrap();
            xmss_sign(&secret_key(seed), root, 0).unwrap()
        })
        .await;
    }
    assert_ne!(a.head_block_root(), b.head_block_root());
    let key_at_index = |node: &Harness| {
        let state = node.get_current_state();
        state.get_validator(REPLACED).unwrap().pubkey
    };
    let key_on_a = key_at_index(&a);
    assert_ne!(key_on_a, key_at_index(&b));
    assert!(check_duties(&a).contains(&(REPLACED as u64)));

    // The node of branch A gets branch B, and the votes for it.
    let blocks = (1..=fork_slot.as_u64())
        .map(|slot| {
            let root = b
                .chain
                .block_root_at_slot(Slot::new(slot), WhenSlotSkipped::None)
                .unwrap()
                .unwrap();
            let block = b.chain.store.get_full_block(&root).unwrap().unwrap();
            b.build_range_sync_block_from_store_blobs(Some(root), Arc::new(block))
        })
        .collect();
    let result = Box::pin(
        a.chain
            .process_chain_segment(blocks, NotifyExecutionLayer::Yes),
    )
    .await;
    assert!(matches!(result, ChainSegmentResult::Successful { .. }));
    let vote = IndexedAttestation::Izar(IndexedAttestationIzar {
        attesting_indices: (0..REPLACED as u64).collect::<Vec<_>>().try_into().unwrap(),
        data: AttestationData {
            slot: fork_slot,
            beacon_block_root: b.head_block_root(),
            target: Checkpoint {
                epoch: Epoch::new(1),
                root: b.head_block_root(),
            },
            ..Default::default()
        },
        signature: Default::default(),
    });
    a.set_current_slot(fork_slot + 1);
    a.chain
        .canonical_head
        .fork_choice_write_lock()
        .on_attestation(
            fork_slot + 1,
            vote.to_ref(),
            AttestationFromBlock::True,
            &spec,
        )
        .unwrap();
    a.chain.recompute_head_at_current_slot().await;
    assert_eq!(a.head_block_root(), b.head_block_root());
    assert_ne!(key_at_index(&a), key_on_a);
    assert!(!check_duties(&a).contains(&(REPLACED as u64)));
    check_duties(&b);
}
