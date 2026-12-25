//! Defines the `BeaconForkChoiceStore` which provides the persistent storage for the `ForkChoice`
//! struct.
//!
//! Additionally, the `BalancesCache` struct is defined; a cache designed to avoid database
//! reads when fork choice requires the validator balances of the justified state.

use crate::{BeaconSnapshot, metrics};
use educe::Educe;
use fixed_bytes::FixedBytesExtended;
use fork_choice::ForkChoiceStore;
use proto_array::JustifiedBalances;
use safe_arith::ArithError;
use ssz_derive::{Decode, Encode};
use state_processing::state_advance::{Error as StateAdvanceError, complete_state_advance};
use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::sync::Arc;
use store::{Error as StoreError, HotColdDB, ItemStore};
use superstruct::superstruct;
use tracing::debug;
use types::{
    AbstractExecPayload, BeaconBlockRef, BeaconState, BeaconStateError, Checkpoint, Epoch, EthSpec,
    Hash256, Slot,
};

#[derive(Debug)]
pub enum Error {
    FailedToReadBlock(StoreError),
    MissingBlock(Hash256),
    FailedToReadState(StoreError),
    MissingState(Hash256),
    BeaconStateError(BeaconStateError),
    UnalignedCheckpoint { block_slot: Slot, state_slot: Slot },
    Arith(ArithError),
    StateAdvance(StateAdvanceError),
}

impl From<BeaconStateError> for Error {
    fn from(e: BeaconStateError) -> Self {
        Error::BeaconStateError(e)
    }
}

impl From<ArithError> for Error {
    fn from(e: ArithError) -> Self {
        Error::Arith(e)
    }
}

/// The number of validator balance sets that are cached within `BalancesCache`.
const MAX_BALANCE_CACHE_SIZE: usize = 4;

#[derive(PartialEq, Clone, Debug)]
pub(crate) struct CacheItem {
    pub(crate) block_root: Hash256,
    pub(crate) epoch: Epoch,
    pub(crate) justified_balances: JustifiedBalances,
}

#[derive(PartialEq, Clone, Default, Debug)]
pub struct BalancesCache {
    pub(crate) items: Vec<CacheItem>,
}

impl BalancesCache {
    /// Add an entry for the given epoch boundary block root, built from `state`.
    ///
    /// The caller must pass a `state` at the epoch boundary slot, so that the cached balances
    /// match the checkpoint state exactly (see `on_verified_block`).
    pub fn insert<E: EthSpec>(
        &mut self,
        epoch_boundary_root: Hash256,
        state: &BeaconState<E>,
    ) -> Result<(), Error> {
        let epoch = state.current_epoch();
        if self.position(epoch_boundary_root, epoch).is_none() {
            let item = CacheItem {
                block_root: epoch_boundary_root,
                epoch,
                justified_balances: JustifiedBalances::from_justified_state(state)?,
            };

            if self.items.len() == MAX_BALANCE_CACHE_SIZE {
                self.items.remove(0);
            }

            self.items.push(item);
        }

        Ok(())
    }

    fn position(&self, block_root: Hash256, epoch: Epoch) -> Option<usize> {
        self.items
            .iter()
            .position(|item| item.block_root == block_root && item.epoch == epoch)
    }

    /// Get the balances for the given `block_root`, if any.
    ///
    /// If some balances are found, they are cloned from the cache.
    pub fn get(&mut self, block_root: Hash256, epoch: Epoch) -> Option<JustifiedBalances> {
        let i = self.position(block_root, epoch)?;
        Some(self.items[i].justified_balances.clone())
    }
}

/// Implements `fork_choice::ForkChoiceStore` in order to provide a persistent backing to the
/// `fork_choice::ForkChoice` struct.
#[derive(Debug, Educe)]
#[educe(PartialEq(bound(E: EthSpec, Hot: ItemStore, Cold: ItemStore)))]
pub struct BeaconForkChoiceStore<E: EthSpec, Hot: ItemStore, Cold: ItemStore> {
    #[educe(PartialEq(ignore))]
    store: Arc<HotColdDB<E, Hot, Cold>>,
    balances_cache: BalancesCache,
    time: Slot,
    finalized_checkpoint: Checkpoint,
    justified_checkpoint: Checkpoint,
    justified_balances: JustifiedBalances,
    justified_state_root: Hash256,
    unrealized_justified_checkpoint: Checkpoint,
    unrealized_justified_state_root: Hash256,
    unrealized_finalized_checkpoint: Checkpoint,
    proposer_boost_root: Hash256,
    equivocating_indices: BTreeSet<u64>,
    _phantom: PhantomData<E>,
}

impl<E, Hot, Cold> BeaconForkChoiceStore<E, Hot, Cold>
where
    E: EthSpec,
    Hot: ItemStore,
    Cold: ItemStore,
{
    /// Initialize `Self` from some `anchor` checkpoint which may or may not be the genesis state.
    ///
    /// ## Specification
    ///
    /// Equivalent to:
    ///
    /// https://github.com/ethereum/eth2.0-specs/blob/v0.12.1/specs/phase0/fork-choice.md#get_forkchoice_store
    ///
    /// ## Notes:
    ///
    /// It is assumed that `anchor` is already persisted in `store`.
    pub fn get_forkchoice_store(
        store: Arc<HotColdDB<E, Hot, Cold>>,
        anchor: BeaconSnapshot<E>,
    ) -> Result<Self, Error> {
        let unadvanced_state_root = anchor.beacon_state_root();
        let mut anchor_state = anchor.beacon_state;
        let mut anchor_block_header = anchor_state.latest_block_header().clone();

        // The anchor state MUST be on an epoch boundary (it should be advanced by the caller).
        if !anchor_state
            .slot()
            .as_u64()
            .is_multiple_of(E::slots_per_epoch())
        {
            return Err(Error::UnalignedCheckpoint {
                block_slot: anchor_block_header.slot,
                state_slot: anchor_state.slot(),
            });
        }

        // Compute the accurate block root for the checkpoint block.
        if anchor_block_header.state_root.is_zero() {
            anchor_block_header.state_root = unadvanced_state_root;
        }
        let anchor_block_root = anchor_block_header.canonical_root();
        let anchor_epoch = anchor_state.current_epoch();
        let justified_checkpoint = Checkpoint {
            epoch: anchor_epoch,
            root: anchor_block_root,
        };
        let finalized_checkpoint = justified_checkpoint;
        let justified_balances = JustifiedBalances::from_justified_state(&anchor_state)?;
        let justified_state_root = anchor_state.canonical_root()?;

        Ok(Self {
            store,
            balances_cache: <_>::default(),
            time: anchor_state.slot(),
            justified_checkpoint,
            justified_balances,
            justified_state_root,
            finalized_checkpoint,
            unrealized_justified_checkpoint: justified_checkpoint,
            unrealized_justified_state_root: justified_state_root,
            unrealized_finalized_checkpoint: finalized_checkpoint,
            proposer_boost_root: Hash256::zero(),
            equivocating_indices: BTreeSet::new(),
            _phantom: PhantomData,
        })
    }

    /// Save the current state of `Self` to a `PersistedForkChoiceStore` which can be stored to the
    /// on-disk database.
    pub fn to_persisted(&self) -> PersistedForkChoiceStore {
        PersistedForkChoiceStore {
            time: self.time,
            finalized_checkpoint: self.finalized_checkpoint,
            justified_checkpoint: self.justified_checkpoint,
            justified_state_root: self.justified_state_root,
            unrealized_justified_checkpoint: self.unrealized_justified_checkpoint,
            unrealized_justified_state_root: self.unrealized_justified_state_root,
            unrealized_finalized_checkpoint: self.unrealized_finalized_checkpoint,
            proposer_boost_root: self.proposer_boost_root,
            equivocating_indices: self.equivocating_indices.clone(),
        }
    }

    /// Restore `Self` from a previously-generated `PersistedForkChoiceStore`.
    pub fn from_persisted(
        persisted: PersistedForkChoiceStore,
        store: Arc<HotColdDB<E, Hot, Cold>>,
    ) -> Result<Self, Error> {
        let justified_checkpoint = persisted.justified_checkpoint;
        let justified_state_root = persisted.justified_state_root;

        let update_cache = true;
        let justified_state = store
            .get_hot_state(&justified_state_root, update_cache)
            .map_err(Error::FailedToReadState)?
            .ok_or(Error::MissingState(justified_state_root))?;

        let justified_balances = JustifiedBalances::from_justified_state(&justified_state)?;
        let mut fc_store = Self {
            store,
            balances_cache: <_>::default(),
            time: persisted.time,
            finalized_checkpoint: persisted.finalized_checkpoint,
            justified_checkpoint,
            justified_balances,
            justified_state_root,
            unrealized_justified_checkpoint: persisted.unrealized_justified_checkpoint,
            unrealized_justified_state_root: persisted.unrealized_justified_state_root,
            unrealized_finalized_checkpoint: persisted.unrealized_finalized_checkpoint,
            proposer_boost_root: persisted.proposer_boost_root,
            equivocating_indices: persisted.equivocating_indices,
            _phantom: PhantomData,
        };
        if fc_store
            .active_izar_fork_epoch()
            .is_some_and(|izar_fork_epoch| justified_checkpoint.epoch < izar_fork_epoch)
        {
            fc_store.set_justified_checkpoint(justified_checkpoint, justified_state_root)?;
        }
        Ok(fc_store)
    }
}

impl<E, Hot, Cold> ForkChoiceStore<E> for BeaconForkChoiceStore<E, Hot, Cold>
where
    E: EthSpec,
    Hot: ItemStore,
    Cold: ItemStore,
{
    type Error = Error;

    fn get_current_slot(&self) -> Slot {
        self.time
    }

    fn set_current_slot(&mut self, slot: Slot) {
        self.time = slot
    }

    fn active_izar_fork_epoch(&self) -> Option<Epoch> {
        self.store
            .get_chain_spec()
            .izar_fork_epoch
            .filter(|fork_epoch| *fork_epoch <= self.time.epoch(E::slots_per_epoch()))
    }

    fn on_verified_block<Payload: AbstractExecPayload<E>>(
        &mut self,
        _block: BeaconBlockRef<E, Payload>,
        block_root: Hash256,
        state: &BeaconState<E>,
    ) -> Result<(), Self::Error> {
        let epoch = state.current_epoch();
        let epoch_boundary_slot = epoch.start_slot(E::slots_per_epoch());

        if state.slot() == epoch_boundary_slot {
            return self.balances_cache.insert(block_root, state);
        }

        let epoch_boundary_root = *state.get_block_root(epoch_boundary_slot)?;
        if self
            .balances_cache
            .position(epoch_boundary_root, epoch)
            .is_some()
        {
            return Ok(());
        }

        // The epoch boundary slot was skipped. We need to make sure to use the boundary state. If
        // not, a slashing included in first post boundary block would cause us to cache incorrect
        // balances.
        let epoch_boundary_state_root = *state.get_state_root(epoch_boundary_slot)?;
        debug!(
            slot = %epoch_boundary_slot,
            state_root = ?epoch_boundary_state_root,
            "Loading epoch boundary state for balances cache"
        );
        let _timer = metrics::start_timer(&metrics::BALANCES_CACHE_BOUNDARY_STATE_LOAD_TIMES);
        let update_cache = true;
        if let Some(epoch_boundary_state) = self
            .store
            .get_hot_state(&epoch_boundary_state_root, update_cache)
            .map_err(Error::FailedToReadState)?
        {
            self.balances_cache
                .insert(epoch_boundary_root, &epoch_boundary_state)?;
        }

        Ok(())
    }

    fn justified_checkpoint(&self) -> &Checkpoint {
        &self.justified_checkpoint
    }

    fn justified_state_root(&self) -> Hash256 {
        self.justified_state_root
    }

    fn justified_balances(&self) -> &JustifiedBalances {
        &self.justified_balances
    }

    fn finalized_checkpoint(&self) -> &Checkpoint {
        &self.finalized_checkpoint
    }

    fn unrealized_justified_checkpoint(&self) -> &Checkpoint {
        &self.unrealized_justified_checkpoint
    }

    fn unrealized_justified_state_root(&self) -> Hash256 {
        self.unrealized_justified_state_root
    }

    fn unrealized_finalized_checkpoint(&self) -> &Checkpoint {
        &self.unrealized_finalized_checkpoint
    }

    fn proposer_boost_root(&self) -> Hash256 {
        self.proposer_boost_root
    }

    fn set_finalized_checkpoint(&mut self, checkpoint: Checkpoint) {
        self.finalized_checkpoint = checkpoint
    }

    fn set_justified_checkpoint(
        &mut self,
        checkpoint: Checkpoint,
        justified_state_root: Hash256,
    ) -> Result<(), Error> {
        self.justified_checkpoint = checkpoint;
        self.justified_state_root = justified_state_root;

        // [New in Izar:EIP8558] The spec's `get_checkpoint_state` advances the state of a checkpoint
        // from before the upgrade across it.
        let balances_epoch = checkpoint
            .epoch
            .max(self.active_izar_fork_epoch().unwrap_or_default());

        if let Some(justified_balances) = self
            .balances_cache
            .get(self.justified_checkpoint.root, balances_epoch)
        {
            metrics::inc_counter(&metrics::BALANCES_CACHE_HITS);
            self.justified_balances = justified_balances;
        } else {
            metrics::inc_counter(&metrics::BALANCES_CACHE_MISSES);

            // Justified state is reasonably useful to cache, it might be finalized soon.
            let update_cache = true;
            let mut state = self
                .store
                .get_hot_state(&self.justified_state_root, update_cache)
                .map_err(Error::FailedToReadState)?
                .ok_or(Error::MissingState(self.justified_state_root))?;

            if state.current_epoch() < balances_epoch {
                complete_state_advance(
                    &mut state,
                    Some(self.justified_state_root),
                    balances_epoch.start_slot(E::slots_per_epoch()),
                    None,
                    self.store.get_chain_spec(),
                )
                .map_err(Error::StateAdvance)?;
                self.balances_cache
                    .insert(self.justified_checkpoint.root, &state)?;
            }

            self.justified_balances = JustifiedBalances::from_justified_state(&state)?;
        }

        Ok(())
    }

    fn set_unrealized_justified_checkpoint(&mut self, checkpoint: Checkpoint, state_root: Hash256) {
        self.unrealized_justified_checkpoint = checkpoint;
        self.unrealized_justified_state_root = state_root;
    }

    fn set_unrealized_finalized_checkpoint(&mut self, checkpoint: Checkpoint) {
        self.unrealized_finalized_checkpoint = checkpoint;
    }

    fn set_proposer_boost_root(&mut self, proposer_boost_root: Hash256) {
        self.proposer_boost_root = proposer_boost_root;
    }

    fn equivocating_indices(&self) -> &BTreeSet<u64> {
        &self.equivocating_indices
    }

    fn extend_equivocating_indices(&mut self, indices: impl IntoIterator<Item = u64>) {
        self.equivocating_indices.extend(indices);
    }
}

pub type PersistedForkChoiceStore = PersistedForkChoiceStoreV28;

/// A container which allows persisting the `BeaconForkChoiceStore` to the on-disk database.
#[superstruct(variants(V28), variant_attributes(derive(Encode, Decode)), no_enum)]
pub struct PersistedForkChoiceStore {
    pub time: Slot,
    pub finalized_checkpoint: Checkpoint,
    pub justified_checkpoint: Checkpoint,
    pub justified_state_root: Hash256,
    pub unrealized_justified_checkpoint: Checkpoint,
    pub unrealized_justified_state_root: Hash256,
    pub unrealized_finalized_checkpoint: Checkpoint,
    pub proposer_boost_root: Hash256,
    pub equivocating_indices: BTreeSet<u64>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use types::{Spec, Validator};

    type E = Spec;

    #[test]
    fn balances_cache_hit_matches_justified_state() {
        let spec = E::default_spec();
        let mut state: BeaconState<E> = BeaconState::new(0, <_>::default(), &spec);
        for i in 0..4u64 {
            state
                .validators_mut()
                .push(Validator {
                    effective_balance: 32_000_000_000,
                    slashed: i == 1,
                    activation_epoch: Epoch::new(0),
                    exit_epoch: spec.far_future_epoch,
                    withdrawable_epoch: spec.far_future_epoch,
                    ..Default::default()
                })
                .unwrap();
        }

        let block_root = Hash256::repeat_byte(1);
        let mut cache = BalancesCache::default();
        cache.insert(block_root, &state).unwrap();

        let cached = cache.get(block_root, state.current_epoch()).unwrap();
        let expected = JustifiedBalances::from_justified_state(&state).unwrap();
        assert_eq!(cached, expected);
        assert!(!cached.slashed_balances.is_empty());
        assert!(cache.get(block_root, state.current_epoch() + 1).is_none());
    }
}

#[cfg(test)]
mod izar_tests {
    use super::*;
    use crate::test_utils::{BeaconChainHarness, EphemeralHarnessType};
    use fork_choice::{AttestationFromBlock, Error as ForkChoiceError, InvalidAttestation};
    use types::{
        AttestationData, ForkName, IndexedAttestation, IndexedAttestationIzar, MinimalEthSpec,
        ValidatorPqRegistration,
    };

    type E = MinimalEthSpec;
    type Harness = BeaconChainHarness<EphemeralHarnessType<E>>;
    const VALIDATORS: usize = 32;

    /// While the justified checkpoint is from before the upgrade to Izar, the votes of the core of
    /// its upgraded state count, and no vote with a target before the upgrade.
    #[tokio::test]
    async fn the_core_decides_the_head_from_the_upgrade_to_izar_on() {
        let fork_epoch = Epoch::new(1);
        let fork_slot = fork_epoch.start_slot(E::slots_per_epoch());
        let mut spec = ForkName::Heze.make_genesis_spec(E::default_spec());
        spec.izar_fork_epoch = Some(fork_epoch);
        spec.core_size = 16;
        spec.orbit_size = 16;
        let spec = Arc::new(spec);
        let builder = || {
            Harness::builder(E::default())
                .spec(spec.clone())
                .deterministic_keypairs(VALIDATORS)
        };
        let mut genesis_state = builder()
            .fresh_ephemeral_store()
            .mock_execution_layer()
            .build()
            .get_current_state();
        for index in 0..VALIDATORS {
            genesis_state
                .validator_pq_registrations_mut()
                .unwrap()
                .push(ValidatorPqRegistration {
                    validator_index: index as u64,
                    pq_data: ssz_types::FixedVector::new(vec![index as u8 + 1; 80]).unwrap(),
                    target_index: index as u64,
                    sweep_threshold: 0,
                    slot: Slot::new(0),
                })
                .unwrap();
        }
        let harness = builder()
            .genesis_state_ephemeral_store(genesis_state.clone())
            .mock_execution_layer()
            .build();

        // Two Heze blocks compete at the last slot before the upgrade.
        let slot = fork_slot - 1;
        harness.set_current_slot(slot);
        let mut heads = vec![];
        for _ in 0..2 {
            let (block, _) = harness.make_block(genesis_state.clone(), slot).await;
            heads.push(block.0.canonical_root());
            harness.process_block_result(block).await.unwrap();
        }
        let mut upgraded = genesis_state;
        complete_state_advance(&mut upgraded, None, fork_slot, None, &spec).unwrap();
        let attesting_set = upgraded.get_attesting_set(fork_epoch).unwrap();
        let (core, orbit): (Vec<u64>, Vec<u64>) =
            (0..VALIDATORS as u64).partition(|index| attesting_set.is_core(*index));
        assert_eq!((core.len(), orbit.len()), (16, 16));

        let canonical_head = &harness.chain.canonical_head;
        let vote = |indices: &[u64], root: Hash256, slot: Slot| {
            let attestation = IndexedAttestation::Izar(IndexedAttestationIzar {
                attesting_indices: indices.to_vec().try_into().unwrap(),
                data: AttestationData {
                    slot,
                    beacon_block_root: root,
                    target: Checkpoint {
                        epoch: slot.epoch(E::slots_per_epoch()),
                        root,
                    },
                    ..Default::default()
                },
                signature: Default::default(),
            });
            canonical_head.fork_choice_write_lock().on_attestation(
                slot + 1,
                attestation.to_ref(),
                AttestationFromBlock::True,
                &spec,
            )
        };
        // Whichever block wins the tie, more validators vote for one and more of the core for the
        // other.
        for (i, more_core) in heads.iter().enumerate() {
            let more_validators = heads[1 - i];
            let slot = fork_slot + i as u64;
            harness.set_current_slot(slot + 1);
            harness.chain.recompute_head_at_current_slot().await;
            vote(&orbit, more_validators, slot).unwrap();
            vote(&core[..7], more_validators, slot).unwrap();
            vote(&core[7..], *more_core, slot).unwrap();
            harness.chain.recompute_head_at_current_slot().await;
            assert_eq!(harness.head_block_root(), *more_core);
        }
        assert!(matches!(
            vote(&core, heads[0], fork_slot - 1),
            Err(ForkChoiceError::InvalidAttestation(
                InvalidAttestation::TargetBeforeIzar { .. }
            ))
        ));

        // A node that restarts weighs votes the same way.
        let fork_choice = canonical_head.fork_choice_read_lock();
        let store = fork_choice.fc_store();
        assert!(store.justified_checkpoint.epoch < fork_epoch);
        assert_eq!(store.justified_balances.num_active_validators, 16);
        let restored = BeaconForkChoiceStore::from_persisted(
            store.to_persisted(),
            harness.chain.store.clone(),
        )
        .unwrap();
        assert_eq!(restored.justified_balances, store.justified_balances);
    }
}
