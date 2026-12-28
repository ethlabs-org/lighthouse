//! The attestations of an Izar block (consensus-specs `specs/izar/validator.md`,
//! "Attestations").
//!
//! Attestations are not aggregated on the network. The proposer builds one `AttestationIzar` for
//! each `AttestationData` from the single attestations in the `SingleAttestationPool`, with a
//! bit for each attester in committee order and their signatures in the order of their
//! validator indices.
//!
//! A block holds at most `MAX_ATTESTATIONS_IZAR` attestations and
//! `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signatures, less those of its attester slashings, of
//! which at most `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` are attestation signatures of the
//! orbit, so that after missed slots the rest is left to the core, whose votes justify. A
//! data position goes to the group with the greatest additional reward that still fits.

use crate::BlockProductionError;
use crate::single_attestation_pool::{PooledSignature, SingleAttestationPool};
use eth_telemetry::orbit::PackingCounts;
use ssz::ProgressiveBitList;
use ssz_types::BitVector;
use state_processing::common::get_attestation_participation_flag_indices;
use state_processing::per_block_processing::verify_attestation_for_block_inclusion;
use state_processing::{ConsensusContext, VerifySignatures};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use tree_hash::TreeHash;
use typenum::Unsigned;
#[cfg(test)]
use types::Slot;
use types::{
    Attestation, AttestationData, AttestationIzar, BeaconState, BeaconStateError, ChainSpec,
    Domain, EthSpec, Hash256, SignedRoot, XmssSignature, XmssSignatures, xmss_verify,
};

/// One single attestation of the pool that earns a reward in the block.
struct Candidate<'a> {
    data: &'a AttestationData,
    data_root: Hash256,
    attester_index: u64,
    pooled: &'a PooledSignature,
    flags: u8,
    base: u64,
    value: u64,
    orbit: bool,
}

/// The attesters taken for one `AttestationData`, with their committees and signatures.
struct Group<'a> {
    data: &'a AttestationData,
    signatures: BTreeMap<u64, (u64, &'a XmssSignature)>,
    selected_orbit: usize,
}

/// Returns the attestations to include in a block on `state`, built from the single
/// attestations of `pool`, with at most `max_signatures` signatures in all.
///
/// `max_signatures` is what the attester slashings of the block leave of its
/// `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` attestation signatures.
///
/// `state` is the state at the slot of the block, before the block is applied. Its committee
/// caches of the previous and the current epoch must be built.
pub fn compute_block_attestations<E: EthSpec>(
    state: &BeaconState<E>,
    pool: &SingleAttestationPool,
    max_signatures: usize,
    spec: &ChainSpec,
    mut counts: Option<&mut PackingCounts>,
) -> Result<Vec<AttestationIzar<E>>, BlockProductionError> {
    if let Some(counts) = counts.as_deref_mut() {
        counts.eligibility_reached = true;
    }
    let mut remaining = rewarded_single_attestations(state, pool, spec)?;
    let weights = state.fork_name_unchecked().participation_flag_weights();
    let mut credited = HashMap::new();
    for candidates in &mut remaining {
        for vote in candidates {
            let set = state.get_attesting_set(vote.data.target.epoch)?;
            let base = state.get_base_reward(vote.attester_index as usize)?;
            vote.base = set
                .attester_base_reward(vote.attester_index, base)
                .map_err(BeaconStateError::from)?;
            vote.orbit = set.is_orbit(vote.attester_index);
        }
    }

    let max_attestations = E::MaxAttestationsIzar::to_usize();

    // The spec's `compute_block_attestations`: keep the first single attestation of each
    // attester for each data, skip one whose attester is not in its committee in `state` or
    // whose signature does not verify against its key in `state`, skip those of the orbit once
    // the block has all the orbit signatures it can carry, and stop at the limits.
    let max_orbit_signatures = spec.max_orbit_attestation_signatures_per_block as usize;
    let mut groups: Vec<Group<'_>> = Vec::new();
    let mut group_positions: HashMap<Hash256, usize> = HashMap::new();
    let mut signature_count = 0usize;
    let mut orbit_signature_count = 0usize;
    while groups.len() < max_attestations && signature_count < max_signatures {
        let mut best = None;
        let left = max_signatures.saturating_sub(signature_count);
        let places = max_attestations.saturating_sub(groups.len());
        // Compare reward per signature, charging at least one place's share
        // of the remaining signatures when not all data fit.
        let min_cost = if remaining.iter().map(Vec::len).sum::<usize>() <= left {
            left
        } else if remaining.len() > places {
            left.div_ceil(places)
        } else {
            1
        };
        for (i, votes) in remaining.iter_mut().enumerate() {
            for vote in votes.iter_mut() {
                let key = (vote.data.target.epoch, vote.attester_index);
                let flags = vote.flags & !credited.get(&key).copied().unwrap_or(0u8);
                vote.value = vote.base.saturating_mul(
                    weights
                        .iter()
                        .enumerate()
                        .filter_map(|(f, w)| (flags & (1 << f) != 0).then_some(*w))
                        .sum(),
                );
            }
            votes.sort_unstable_by_key(|v| (Reverse(v.value), v.attester_index));
            let mut orbit = max_orbit_signatures.saturating_sub(orbit_signature_count);
            let (score, count) = votes
                .iter()
                .take_while(|v| v.value != 0)
                .filter(|v| {
                    if !v.orbit {
                        return true;
                    }
                    if orbit == 0 {
                        return false;
                    }
                    orbit = orbit.saturating_sub(1);
                    true
                })
                .take(left)
                .fold((0u64, 0usize), |(sum, n), v| {
                    (sum.saturating_add(v.value), n.saturating_add(1))
                });
            if let Some(first) = votes.first() {
                let rate = (u128::from(score) << 32)
                    .checked_div(count.max(min_cost) as u128)
                    .unwrap_or_default();
                best = best.max(Some((rate, score, Reverse(first.data_root), i)));
            }
        }
        let Some((_, score, _, i)) = best else { break };
        if score == 0 {
            break;
        }
        // Check the provisional winner on the proposal branch. If it loses votes,
        // compare its reduced score with the other groups before spending a place.
        let mut candidates = remaining.swap_remove(i);
        let mut left = max_signatures.saturating_sub(signature_count);
        let mut orbit = max_orbit_signatures.saturating_sub(orbit_signature_count);
        let mut retry = false;
        for vote in &mut candidates {
            if left == 0 || vote.value == 0 {
                break;
            }
            if vote.orbit && orbit == 0 {
                continue;
            }
            let ci = vote.pooled.committee_index;
            if ci >= state.get_committee_count_at_slot(vote.data.slot)?
                || !state
                    .get_beacon_committee(vote.data.slot, ci)?
                    .committee
                    .contains(&(vote.attester_index as usize))
                || !is_signature_valid_in_state(state, vote, spec)?
            {
                vote.base = 0;
                retry = true;
                continue;
            }
            left = left.saturating_sub(1);
            if vote.orbit {
                orbit = orbit.saturating_sub(1);
            }
        }
        if retry {
            candidates.retain(|v| v.base != 0);
            remaining.push(candidates);
            continue;
        }
        for candidate in &candidates {
            if candidate.value == 0 {
                break;
            }
            if signature_count >= max_signatures {
                if let Some(counts) = counts.as_deref_mut() {
                    counts.examined_subset = true;
                }
                break;
            }
            let data = candidate.data;
            let committee_index = candidate.pooled.committee_index;
            let attester_index = candidate.attester_index;

            let is_orbit = candidate.orbit;
            if is_orbit && orbit_signature_count >= max_orbit_signatures {
                if let Some(counts) = counts.as_deref_mut() {
                    counts.examined_subset = true;
                }
                continue;
            }
            // The pool already deduplicates (vote data, attester) before this scan.
            if let Some(counts) = counts.as_deref_mut() {
                let count = if is_orbit {
                    &mut counts.eligible_orbit
                } else {
                    &mut counts.eligible_core
                };
                *count = count.saturating_add(1);
            }
            let position = match group_positions.get(&candidate.data_root) {
                Some(position) => *position,
                None => {
                    if groups.len() >= max_attestations {
                        continue;
                    }
                    groups.push(Group {
                        data,
                        signatures: BTreeMap::new(),
                        selected_orbit: 0,
                    });
                    let position = groups.len().saturating_sub(1);
                    group_positions.insert(candidate.data_root, position);
                    position
                }
            };
            let Some(group) = groups.get_mut(position) else {
                continue;
            };
            if let std::collections::btree_map::Entry::Vacant(entry) =
                group.signatures.entry(attester_index)
            {
                entry.insert((committee_index, &candidate.pooled.signature));
                *credited
                    .entry((data.target.epoch, attester_index))
                    .or_default() |= candidate.flags;
                signature_count = signature_count.saturating_add(1);
                if is_orbit {
                    orbit_signature_count = orbit_signature_count.saturating_add(1);
                    if counts.is_some() {
                        group.selected_orbit = group.selected_orbit.saturating_add(1);
                    }
                }
            }
        }
    }
    if let Some(counts) = counts.as_deref_mut() {
        counts.examined_subset |= !remaining.is_empty();
        counts.eligibility_finished = true;
    }
    let mut attestations = Vec::with_capacity(groups.len());
    for group in groups {
        let attestation = build_attestation(state, &group)?;
        // The block must not be lost to an attestation that the state transition refuses.
        let mut ctxt = ConsensusContext::new(state.slot());
        let is_valid = verify_attestation_for_block_inclusion(
            state,
            Attestation::Izar(attestation.clone()).to_ref(),
            &mut ctxt,
            VerifySignatures::False,
            spec,
        )
        .is_ok();
        if let Some(counts) = counts.as_deref_mut() {
            let orbit = group.selected_orbit;
            let core = group.signatures.len().saturating_sub(orbit);
            if is_valid {
                counts.selected_orbit = counts.selected_orbit.saturating_add(orbit);
                counts.selected_core = counts.selected_core.saturating_add(core);
            } else {
                // These assessed positions failed the normal final group check.
                counts.eligible_orbit = counts.eligible_orbit.saturating_sub(orbit);
                counts.eligible_core = counts.eligible_core.saturating_sub(core);
            }
        }
        if is_valid {
            attestations.push(attestation);
        }
    }
    Ok(attestations)
}

/// The single attestations of `pool` that a block on `state` can include and that earn a
/// reward, grouped by attestation data.
fn rewarded_single_attestations<'a, E: EthSpec>(
    state: &BeaconState<E>,
    pool: &'a SingleAttestationPool,
    spec: &ChainSpec,
) -> Result<Vec<Vec<Candidate<'a>>>, BlockProductionError> {
    let block_slot = state.slot();
    let current_epoch = state.current_epoch();
    let previous_epoch = state.previous_epoch();
    // The slot of the parent block, which the head flag of an attestation depends on.
    let parent_slot = state.latest_block_header().slot;

    let mut ranked = Vec::new();

    for pooled_attestation in pool.iter() {
        let data = &pooled_attestation.data;
        let target_epoch = data.target.epoch;

        // The conditions of `process_attestation` on the data.
        let Some(inclusion_delay) = block_slot.as_u64().checked_sub(data.slot.as_u64()) else {
            continue;
        };
        if inclusion_delay < spec.min_attestation_inclusion_delay
            || target_epoch != data.slot.epoch(E::slots_per_epoch())
            || data.index >= 2
        {
            continue;
        }
        let (justified_checkpoint, epoch_participation) = if target_epoch == current_epoch {
            (
                state.current_justified_checkpoint(),
                state.current_epoch_participation()?,
            )
        } else if target_epoch == previous_epoch {
            (
                state.previous_justified_checkpoint(),
                state.previous_epoch_participation()?,
            )
        } else {
            continue;
        };
        if data.source != justified_checkpoint {
            continue;
        }
        // The flags that the attestation earns. An attestation whose payload status index does
        // not fit a vote for the block of its own slot is not valid in a block.
        let Ok(flag_indices) = get_attestation_participation_flag_indices(
            state,
            data,
            Some(parent_slot),
            inclusion_delay,
            spec,
        ) else {
            continue;
        };

        // The attesters that are not yet credited with every flag the attestation earns.
        let mut candidates = Vec::new();
        let data_root = data.tree_hash_root();
        for (&attester_index, pooled) in &pooled_attestation.signatures {
            let Some(participation) = epoch_participation.get(attester_index as usize) else {
                continue;
            };
            let flags = flag_indices
                .iter()
                .filter(|&&f| !participation.has_flag(f).unwrap_or(true))
                .fold(0u8, |bits, &f| bits | (1 << f));
            if flags != 0 {
                candidates.push(Candidate {
                    data,
                    data_root,
                    attester_index,
                    pooled,
                    flags,
                    base: 0,
                    value: 0,
                    orbit: false,
                });
            }
        }
        if candidates.is_empty() {
            continue;
        }

        ranked.push(candidates);
    }
    Ok(ranked)
}

/// Whether the signature of `candidate` is valid for the key that its attester has in `state`.
///
/// Gossip verified the signature against the head state of that time. Another branch can give
/// the attester another key, so the signature is verified again unless the key and the signing
/// root are the ones it was verified for.
fn is_signature_valid_in_state<E: EthSpec>(
    state: &BeaconState<E>,
    candidate: &Candidate<'_>,
    spec: &ChainSpec,
) -> Result<bool, BeaconStateError> {
    let xmss_pubkey = state.get_validator_xmss_pubkey(candidate.attester_index as usize)?;
    let domain = spec.get_domain(
        candidate.data.target.epoch,
        Domain::BeaconAttester,
        &state.fork(),
        state.genesis_validators_root(),
    );
    let signing_root = candidate.data.signing_root(domain);
    if xmss_pubkey == candidate.pooled.xmss_pubkey && signing_root == candidate.pooled.signing_root
    {
        return Ok(true);
    }
    Ok(xmss_verify(
        &xmss_pubkey,
        signing_root,
        &candidate.pooled.signature,
    ))
}

/// The attestation of the attesters of `group`: a bit for each of them in the order of their
/// committees, and their signatures in the order of their validator indices.
fn build_attestation<E: EthSpec>(
    state: &BeaconState<E>,
    group: &Group<'_>,
) -> Result<AttestationIzar<E>, BlockProductionError> {
    let data = group.data;
    let committee_indices: BTreeSet<u64> = group
        .signatures
        .values()
        .map(|(committee_index, _)| *committee_index)
        .collect();

    let mut committee_bits: BitVector<E::MaxCommitteesPerSlot> = BitVector::default();
    let mut attester_bits = Vec::new();
    for &committee_index in &committee_indices {
        committee_bits.set(committee_index as usize, true)?;
        let committee = state.get_beacon_committee(data.slot, committee_index)?;
        attester_bits.extend(
            committee
                .committee
                .iter()
                .map(|validator_index| group.signatures.contains_key(&(*validator_index as u64))),
        );
    }
    let mut aggregation_bits = ProgressiveBitList::with_capacity(attester_bits.len());
    for (position, is_attester) in attester_bits.into_iter().enumerate() {
        if is_attester {
            aggregation_bits.set(position, true)?;
        }
    }

    // In the order of the validator indices, which is that of the keys.
    let signatures = group
        .signatures
        .values()
        .map(|(_, signature)| (*signature).clone())
        .collect();

    Ok(AttestationIzar {
        aggregation_bits,
        data: data.clone(),
        signature: XmssSignatures::<E>::new(signatures)
            .map_err(BlockProductionError::SszTypesError)?,
        committee_bits,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use state_processing::per_epoch_processing::izar::initialize_attesting_sets;
    use types::{
        ForkName, MinimalEthSpec, RelativeEpoch, SingleAttestationIzar, Validator,
        test_utils::izar::empty_izar_state_bytes, xmss_deposit_pubkey, xmss_sign,
    };
    type E = MinimalEthSpec;

    // Gossip allows votes that a proposer cannot include on the current branch.
    // Test the data filter separately from XMSS verification and packing budgets.
    #[test]
    fn filter_single_votes_against_the_proposal_state() {
        let spec = ForkName::Izar.make_genesis_spec(E::default_spec());
        let mut state = BeaconState::<E>::from_ssz_bytes(&empty_izar_state_bytes(), &spec).unwrap();
        state.validators_mut().push(Validator::default()).unwrap();
        state.rotate_participation_flags().unwrap();
        state.rotate_participation_flags().unwrap();
        *state.slot_mut() = Slot::new(2 * E::slots_per_epoch() + 1);
        state.current_justified_checkpoint_mut().root = Hash256::repeat_byte(1);
        let current = AttestationData {
            slot: state.current_epoch().start_slot(E::slots_per_epoch()),
            source: state.current_justified_checkpoint(),
            target: types::Checkpoint {
                epoch: state.current_epoch(),
                ..Default::default()
            },
            ..Default::default()
        };
        let previous = AttestationData {
            slot: current.slot - 1,
            source: state.previous_justified_checkpoint(),
            target: types::Checkpoint {
                epoch: state.previous_epoch(),
                ..Default::default()
            },
            ..Default::default()
        };
        let same_slot = Hash256::repeat_byte(2);
        state.set_block_root(current.slot, same_slot).unwrap();
        let eligible = |data| {
            let mut pool = SingleAttestationPool::default();
            let vote = SingleAttestationIzar {
                committee_index: 0,
                attester_index: 0,
                data,
                signature: XmssSignature::empty(),
            };
            pool.insert::<E>(&vote, types::XmssPublicKey::empty(), Hash256::ZERO);
            !rewarded_single_attestations(&state, &pool, &spec)
                .unwrap()
                .is_empty()
        };
        assert!(eligible(current.clone()));
        assert!(eligible(previous.clone()));
        assert!(!eligible(AttestationData {
            source: previous.source,
            ..current.clone()
        }));
        assert!(!eligible(AttestationData {
            source: current.source,
            ..previous.clone()
        }));
        assert!(!eligible(AttestationData {
            slot: previous.slot,
            ..current.clone()
        }));
        assert!(!eligible(AttestationData {
            slot: state.slot(),
            ..current.clone()
        }));
        assert!(!eligible(AttestationData {
            index: 2,
            ..current.clone()
        }));
        assert!(!eligible(AttestationData {
            index: 1,
            beacon_block_root: same_slot,
            ..current.clone()
        }));
        assert!(eligible(AttestationData {
            index: 0,
            beacon_block_root: same_slot,
            ..current
        }));
        assert!(!eligible(AttestationData::default()));
    }

    #[test]
    fn packs_delayed_votes_in_index_order_with_independent_orbit_budget() {
        let mut spec = ForkName::Izar.make_genesis_spec(E::default_spec());
        spec.core_size = 16;
        spec.orbit_size = 16;
        let mut state = BeaconState::<E>::from_ssz_bytes(&empty_izar_state_bytes(), &spec).unwrap();
        let keys = (1..=32)
            .map(|seed| xmss::XmssSecretKey::from_seed_pruned(&[seed; 32], 0..=1).unwrap())
            .collect::<Vec<_>>();
        for key in &keys {
            state
                .validators_mut()
                .push(Validator {
                    pubkey: xmss_deposit_pubkey(&key.public_key()),
                    effective_balance: 32_000_000_000,
                    activation_epoch: E::genesis_epoch(),
                    max_effective_balance: spec.max_effective_balance_izar,
                    ..Default::default()
                })
                .unwrap();
        }
        initialize_attesting_sets(&mut state, &spec).unwrap();
        state.rotate_participation_flags().unwrap();
        state.rotate_participation_flags().unwrap();
        *state.slot_mut() = Slot::new(6);
        state
            .build_committee_cache(RelativeEpoch::Current, &spec)
            .unwrap();
        state_processing::epoch_cache::initialize_epoch_cache(&mut state, &spec).unwrap();
        let mut pool = SingleAttestationPool::default();
        let mut unequal = SingleAttestationPool::default();
        for slot in [Slot::new(3), Slot::new(5)] {
            let data = AttestationData {
                slot,
                ..Default::default()
            };
            let root = data.signing_root(spec.get_domain(
                data.target.epoch,
                Domain::BeaconAttester,
                &state.fork(),
                state.genesis_validators_root(),
            ));
            for committee in state.get_beacon_committees_at_slot(slot).unwrap() {
                for &i in committee.committee.iter().rev() {
                    let key = &keys[i];
                    let single = SingleAttestationIzar {
                        committee_index: committee.index,
                        attester_index: i as u64,
                        data: data.clone(),
                        signature: xmss_sign(key, root, 0).unwrap(),
                    };
                    pool.insert::<E>(&single, key.public_key(), root);
                    if slot == Slot::new(3) || unequal.iter().count() == 1 {
                        unequal.insert::<E>(&single, key.public_key(), root);
                    }
                }
            }
        }
        let first = compute_block_attestations(&state, &unequal, 4, &spec, None).unwrap();
        assert_eq!(first[0].data.slot, Slot::new(5));
        assert_eq!(first[1].data.slot, Slot::new(3));
        assert_eq!(first[1].signature.len(), 3);
        let pack = |budget, orbit_budget| {
            let mut spec = spec.clone();
            spec.max_orbit_attestation_signatures_per_block = orbit_budget;
            let votes = compute_block_attestations(&state, &pool, budget, &spec, None).unwrap();
            let mut indices = vec![];
            for vote in votes {
                let mut ctxt = ConsensusContext::new(state.slot());
                let att = Attestation::Izar(vote);
                let verified = verify_attestation_for_block_inclusion(
                    &state,
                    att.to_ref(),
                    &mut ctxt,
                    VerifySignatures::True,
                    &spec,
                )
                .unwrap();
                indices.extend(verified.attesting_indices_to_vec());
            }
            indices
        };
        let all = pack(32, 32);
        assert_eq!(all.len(), 8);
        let set = state.get_attesting_set(state.current_epoch()).unwrap();
        let core = all.iter().filter(|&&i| set.is_core(i)).count();
        assert!((1..8).contains(&core));
        assert_eq!(pack(32, 0).len(), core);
        assert_eq!(pack(32, 1).len(), core + 1);
        assert_eq!(pack(3, 32).len(), 3);
    }
}
