//! Access to the XMSS keys of the head's validators while the head block is from before Izar.

use crate::{BeaconChainError, BeaconChainTypes, BeaconStore, canonical_head::CanonicalHead};
use parking_lot::Mutex;
use state_processing::{
    builder_deposits_cache::OnboardBuildersCache, state_advance::complete_state_advance,
};
use types::{BeaconState, ChainSpec, EthSpec};

/// Calls `f` with the state that Izar messages are verified against: the head state, advanced
/// through the upgrade if the head block is from before it.
///
/// The advanced state goes into the store's cache, as that of the state advance timer does, so
/// the upgrade runs at most once for each head. Usually the timer has already run it.
pub(crate) fn with_izar_head_state<T: BeaconChainTypes, R>(
    canonical_head: &CanonicalHead<T>,
    store: &BeaconStore<T>,
    builder_onboarding_cache: Option<&OnboardBuildersCache>,
    spec: &ChainSpec,
    f: impl FnOnce(&BeaconState<T::EthSpec>) -> R,
) -> Result<R, BeaconChainError> {
    // Messages that arrive together must not all run the upgrade.
    static UPGRADE_LOCK: Mutex<()> = Mutex::new(());

    let head = canonical_head.cached_head();
    let head_state = &head.snapshot.beacon_state;
    let upgrade_slot = match spec.izar_fork_epoch {
        Some(fork_epoch) if !head_state.fork_name_unchecked().izar_enabled() => {
            fork_epoch.start_slot(T::EthSpec::slots_per_epoch())
        }
        _ => return Ok(f(head_state)),
    };

    let _guard = UPGRADE_LOCK.lock();
    let (mut state_root, mut state) = store
        .get_advanced_hot_state(head.head_block_root(), upgrade_slot, head.head_state_root())?
        .ok_or(BeaconChainError::MissingBeaconState(head.head_state_root()))?;
    // Store each state on the way, as block import does: every state in the database needs the one
    // before it, or pruning takes the first Izar block for one of an abandoned branch.
    while state.slot() < upgrade_slot {
        let next_slot = state.slot() + 1;
        complete_state_advance(
            &mut state,
            Some(state_root),
            next_slot,
            builder_onboarding_cache,
            spec,
        )?;
        state_root = state.update_tree_hash_cache()?;
        store.put_state(&state_root, &state)?;
    }
    drop(_guard);

    Ok(f(&state))
}
