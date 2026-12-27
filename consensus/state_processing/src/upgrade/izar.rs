use crate::per_epoch_processing::izar::initialize_attesting_sets;
use crate::upgrade::gloas::compute_ptcs_with_lookahead;
use bls::PublicKeyBytes;
use milhouse::{ProgressiveList, Vector};
use safe_arith::SafeArith;
use ssz_types::FixedVector;
use std::collections::{HashMap, HashSet};
use std::mem;
use types::{
    Address, AttestingSet, BeaconState, BeaconStateError as Error, BeaconStateHeze,
    BeaconStateIzar, Builder, BuilderPendingPayment, BuilderPendingWithdrawal, ChainSpec, Epoch,
    EthSpec, Fork, ForkName, Hash256, PendingPartialWithdrawal, Slot, Validator,
    ValidatorPqRegistration, VrfRoot, XmssPublicKey, compute_legacy_vrf_root,
    compute_legacy_xmss_pubkey, legacy_deposit_xmss_pubkey, xmss_deposit_pubkey,
};

/// Transform a `Heze` state into an `Izar` state.
pub fn upgrade_to_izar<E: EthSpec>(
    pre_state: &mut BeaconState<E>,
    spec: &ChainSpec,
) -> Result<(), Error> {
    let post = upgrade_state_to_izar(pre_state, spec)?;

    *pre_state = post;

    Ok(())
}

pub fn upgrade_state_to_izar<E: EthSpec>(
    pre_state: &mut BeaconState<E>,
    spec: &ChainSpec,
) -> Result<BeaconState<E>, Error> {
    let epoch = pre_state.current_epoch();
    // The quorum of the builder payments counts the stake before the upgrade.
    pre_state.build_total_active_balance_cache(spec)?;
    let builder_payment_quorum = pre_state
        .get_total_active_balance()?
        .safe_div(E::slots_per_epoch())?
        .safe_mul(spec.builder_payment_threshold_numerator)?
        .safe_div(spec.builder_payment_threshold_denominator)?;
    // Pending deposits name validators by their BLS public keys.
    pre_state.update_pubkey_cache()?;
    let pre = pre_state.as_heze_mut()?;

    let mut registry = Registry::upgrade::<E>(pre, spec)?;
    registry.process_consolidations::<E>(pre, epoch, spec)?;
    let pending_partial_withdrawals = registry.retain_pending_partial_withdrawals::<E>(pre)?;
    registry.initiate_legacy_validator_exits(epoch, spec)?;
    let new_validators = registry.process_legacy_deposits::<E>(pre, epoch, spec)?;
    registry.update_effective_balances(spec)?;
    let builders = upgrade_builders(pre, epoch, builder_payment_quorum, spec)?;

    let previous_epoch_ptcs = pre
        .ptc_window
        .iter()
        .take(E::slots_per_epoch() as usize)
        .map(|ptc| ptc.iter().copied().take(E::ptc_size_izar()).collect())
        .collect::<Vec<Vec<u64>>>();

    // Where possible, use something like `mem::take` to move fields from behind the &mut
    // reference. For other fields that don't have a good default value, use `clone`.
    //
    // Fixed size vectors get cloned because replacing them would require the same size
    // allocation as cloning.
    let mut post = BeaconState::Izar(BeaconStateIzar {
        // Versioning
        genesis_time: pre.genesis_time,
        genesis_validators_root: pre.genesis_validators_root,
        slot: pre.slot,
        fork: Fork {
            previous_version: pre.fork.current_version,
            current_version: spec.izar_fork_version,
            epoch,
        },
        // History
        latest_block_header: pre.latest_block_header.clone(),
        block_roots: pre.block_roots.clone(),
        state_roots: pre.state_roots.clone(),
        historical_roots: mem::take(&mut pre.historical_roots),
        // Registry
        validators: ProgressiveList::try_from_iter(
            registry.validators.into_iter().map(Into::into),
        )?,
        balances: ProgressiveList::try_from_iter(registry.balances)?,
        // Randomness
        randao_mixes: pre.randao_mixes.clone(),
        // Slashings
        slashings: pre.slashings.clone(),
        // Participation
        previous_epoch_participation: with_new_validators(
            mem::take(&mut pre.previous_epoch_participation),
            new_validators,
        )?,
        current_epoch_participation: with_new_validators(
            mem::take(&mut pre.current_epoch_participation),
            new_validators,
        )?,
        // Finality
        justification_bits: pre.justification_bits.clone(),
        previous_justified_checkpoint: pre.previous_justified_checkpoint,
        current_justified_checkpoint: pre.current_justified_checkpoint,
        finalized_checkpoint: pre.finalized_checkpoint,
        // Inactivity
        inactivity_scores: with_new_validators(
            mem::take(&mut pre.inactivity_scores),
            new_validators,
        )?,
        // Execution Bid
        latest_execution_payload_bid: pre.latest_execution_payload_bid.clone(),
        // Capella
        next_withdrawal_index: pre.next_withdrawal_index,
        next_withdrawal_validator_index: pre.next_withdrawal_validator_index,
        historical_summaries: pre.historical_summaries.clone(),
        // Electra
        // [Modified in Izar:EIP8558] The queue holds late registrations only, which use no churn.
        deposit_balance_to_consume: 0,
        exit_balance_to_consume: pre.exit_balance_to_consume,
        earliest_exit_epoch: pre.earliest_exit_epoch,
        consolidation_balance_to_consume: pre.consolidation_balance_to_consume,
        earliest_consolidation_epoch: pre.earliest_consolidation_epoch,
        pending_deposits: ProgressiveList::default(),
        pending_partial_withdrawals: ProgressiveList::try_from_iter(pending_partial_withdrawals)?,
        // `process_consolidations` applied or dropped every pending consolidation.
        pending_consolidations: ProgressiveList::default(),
        // Placeholder, computed below.
        proposer_lookahead: Vector::from_elem(0)?,
        // Gloas
        builders: ProgressiveList::try_from_iter(builders.builders.into_iter().map(Into::into))?,
        next_withdrawal_builder_index: pre.next_withdrawal_builder_index,
        execution_payload_availability: pre.execution_payload_availability.clone(),
        builder_pending_payments: Vector::new(builders.pending_payments)?,
        builder_pending_withdrawals: ProgressiveList::try_from_iter(builders.pending_withdrawals)?,
        latest_block_hash: pre.latest_block_hash,
        payload_expected_withdrawals: mem::take(&mut pre.payload_expected_withdrawals),
        // Placeholder, computed below.
        ptc_window: Vector::from_elem(FixedVector::from_elem(0))?,
        // Izar
        attesting_sets: Vector::from_elem(AttestingSet::default())?,
        core_entry_balance: 0,
        // Caches
        //
        // The upgrade changes the key and the effective balance of validators, and who attests
        // in the current and next epochs. Only the slashed validators stay the same.
        total_active_balance: None,
        progressive_balances_cache: <_>::default(),
        committee_caches: <_>::default(),
        pubkey_cache: <_>::default(),
        exit_cache: <_>::default(),
        slashings_cache: mem::take(&mut pre.slashings_cache),
        epoch_cache: <_>::default(),
    });

    let candidates = initialize_attesting_sets(&mut post, spec)?;

    // The proposers and committees that Heze computed can include validators that have exited.
    let mut proposer_lookahead = Vec::with_capacity(E::proposer_lookahead_slots());
    for (i, candidates) in candidates.iter().enumerate() {
        let proposers =
            post.compute_beacon_proposer_indices_from(epoch.safe_add(i as u64)?, candidates, spec)?;
        proposer_lookahead.extend(proposers.into_iter().map(|index| index as u64));
    }
    *post.proposer_lookahead_mut()? = Vector::new(proposer_lookahead)?;

    let ptcs = previous_epoch_ptcs
        .into_iter()
        .chain(compute_ptcs_with_lookahead(&post, spec)?)
        .map(FixedVector::new)
        .collect::<Result<Vec<_>, _>>()?;
    *post.ptc_window_izar_mut()? = Vector::new(ptcs)?;

    Ok(post)
}

/// The validators and balances of the Izar state while the upgrade computes them.
struct Registry {
    validators: Vec<Validator>,
    balances: Vec<u64>,
    /// Whether each validator has the key derived from its BLS public key, with which nobody can
    /// sign, since it has no registered key (the spec's `is_legacy_validator`).
    is_legacy: Vec<bool>,
}

impl Registry {
    /// The spec's `upgrade_validators_to_izar`.
    fn upgrade<E: EthSpec>(pre: &BeaconStateHeze<E>, spec: &ChainSpec) -> Result<Self, Error> {
        let mut validators = Vec::with_capacity(pre.validators.len());
        for validator in pre.validators.iter() {
            validators.push(Validator {
                version: 0,
                pubkey: xmss_deposit_pubkey(&compute_legacy_xmss_pubkey(&validator.pubkey)),
                vrf_root: compute_legacy_vrf_root(&validator.pubkey),
                execution_address: validator
                    .get_execution_withdrawal_address(spec)
                    .unwrap_or(Address::ZERO),
                max_effective_balance: validator.get_max_effective_balance(spec, ForkName::Heze),
                withdrawal_credentials: Hash256::ZERO,
                effective_balance: validator.effective_balance,
                slashed: validator.slashed,
                activation_eligibility_epoch: validator.activation_eligibility_epoch,
                activation_epoch: validator.activation_epoch,
                exit_epoch: validator.exit_epoch,
                withdrawable_epoch: validator.withdrawable_epoch,
            });
        }
        let mut registry = Self {
            is_legacy: vec![true; validators.len()],
            balances: pre.balances.iter().copied().collect(),
            validators,
        };

        for registration in finalized_registrations(pre) {
            if registration.validator_index != registration.target_index {
                continue;
            }
            let index = registration.validator_index as usize;
            let validator = registry.validator_mut(index)?;
            let (xmss_pubkey, vrf_root) = registration.pq_data.split_at(40);
            let xmss_pubkey = xmss_deposit_pubkey(&XmssPublicKey::from(
                <[u8; 40]>::try_from(xmss_pubkey).map_err(|_| Error::InvalidPqRegistration)?,
            ));
            let is_legacy = xmss_pubkey == validator.pubkey;
            validator.pubkey = xmss_pubkey;
            validator.vrf_root = VrfRoot::from_slice(vrf_root);

            // The spec's `get_upgrade_sweep_threshold`. The validator holds its maximum effective
            // balance of Heze until here.
            let sweep_threshold = u64::from(registration.sweep_threshold)
                .safe_mul(spec.effective_balance_increment)?;
            if (spec.min_activation_balance..=spec.max_effective_balance_izar)
                .contains(&sweep_threshold)
            {
                validator.max_effective_balance = sweep_threshold;
            }
            validator.max_effective_balance = validator
                .max_effective_balance
                .max(validator.effective_balance);

            *registry
                .is_legacy
                .get_mut(index)
                .ok_or(Error::UnknownValidator(index))? = is_legacy;
        }

        Ok(registry)
    }

    /// The spec's `process_consolidations`: applies the pending consolidations and then those
    /// that validators registered.
    fn process_consolidations<E: EthSpec>(
        &mut self,
        pre: &BeaconStateHeze<E>,
        epoch: Epoch,
        spec: &ChainSpec,
    ) -> Result<(), Error> {
        let mut consolidations = pre
            .pending_consolidations
            .iter()
            .map(|consolidation| (consolidation.source_index, consolidation.target_index))
            .collect::<Vec<_>>();
        for registration in finalized_registrations(pre) {
            if registration.validator_index != registration.target_index
                && self
                    .validator(registration.validator_index as usize)?
                    .exit_epoch
                    == spec.far_future_epoch
            {
                consolidations.push((registration.validator_index, registration.target_index));
            }
        }

        // The balances that are reserved for pending partial withdrawals stay with the source.
        let mut locked_balances = HashMap::<u64, u64>::new();
        for withdrawal in pre.pending_partial_withdrawals.iter() {
            locked_balances
                .entry(withdrawal.validator_index)
                .or_default()
                .safe_add_assign(withdrawal.amount)?;
        }

        for (source_index, target_index) in consolidations {
            let locked_balance = locked_balances.get(&source_index).copied().unwrap_or(0);
            let (source_index, target_index) = (source_index as usize, target_index as usize);
            let source = self.validator(source_index)?;
            let target = self.validator(target_index)?;
            if source.activation_epoch > epoch
                || source.slashed
                || target.exit_epoch != spec.far_future_epoch
                || self.is_legacy(target_index)?
            {
                continue;
            }

            let target_capacity = target
                .max_effective_balance
                .saturating_sub(self.balance(target_index)?);
            let unlocked_balance = self.balance(source_index)?.saturating_sub(locked_balance);
            let amount = target_capacity.min(unlocked_balance);
            self.balance_mut(source_index)?.safe_sub_assign(amount)?;
            self.balance_mut(target_index)?.safe_add_assign(amount)?;
        }
        Ok(())
    }

    /// The spec's `process_legacy_deposits`: a pending deposit tops up the validator with its BLS
    /// public key, or creates an exited validator, which refunds it, with a key derived from its
    /// public key and withdrawal credentials. A later deposit for that key tops it up. A deposit
    /// with BLS withdrawal credentials cannot be refunded and is dropped. Returns the number of
    /// validators created.
    fn process_legacy_deposits<E: EthSpec>(
        &mut self,
        pre: &BeaconStateHeze<E>,
        epoch: Epoch,
        spec: &ChainSpec,
    ) -> Result<usize, Error> {
        let withdrawable_epoch = epoch.safe_add(spec.min_validator_withdrawability_delay)?;
        let mut new_pubkey_to_index = HashMap::<XmssPublicKey, usize>::new();
        for deposit in pre.pending_deposits.iter() {
            if let Some(index) = pre.pubkey_cache.get(&deposit.pubkey) {
                self.balance_mut(index)?.safe_add_assign(deposit.amount)?;
                continue;
            }
            if deposit.withdrawal_credentials.as_slice().first()
                == Some(&spec.bls_withdrawal_prefix_byte)
            {
                continue;
            }
            let pubkey =
                legacy_deposit_xmss_pubkey(&deposit.pubkey, &deposit.withdrawal_credentials);
            if let Some(&index) = new_pubkey_to_index.get(&pubkey) {
                self.balance_mut(index)?.safe_add_assign(deposit.amount)?;
                continue;
            }
            new_pubkey_to_index.insert(pubkey, self.validators.len());
            let mut validator = Validator::from_deposit(
                xmss_deposit_pubkey(&pubkey),
                deposit.withdrawal_credentials,
                deposit.amount,
                ForkName::Izar,
                spec,
            );
            validator.vrf_root = compute_legacy_vrf_root(&deposit.pubkey);
            validator.exit_epoch = epoch;
            validator.withdrawable_epoch = withdrawable_epoch;
            self.validators.push(validator);
            self.balances.push(deposit.amount);
        }
        Ok(new_pubkey_to_index.len())
    }

    /// The spec's `process_legacy_partial_withdrawals`: the pending partial withdrawals without
    /// those of legacy validators, which exit at the upgrade.
    fn retain_pending_partial_withdrawals<E: EthSpec>(
        &self,
        pre: &BeaconStateHeze<E>,
    ) -> Result<Vec<PendingPartialWithdrawal>, Error> {
        let mut pending_partial_withdrawals = vec![];
        for withdrawal in pre.pending_partial_withdrawals.iter() {
            if !self.is_legacy(withdrawal.validator_index as usize)? {
                pending_partial_withdrawals.push(withdrawal.clone());
            }
        }
        Ok(pending_partial_withdrawals)
    }

    /// The spec's `initiate_legacy_validator_exits`.
    fn initiate_legacy_validator_exits(
        &mut self,
        epoch: Epoch,
        spec: &ChainSpec,
    ) -> Result<(), Error> {
        let withdrawable_epoch =
            epoch.safe_add(spec.unregistered_validator_withdrawability_delay)?;
        for (validator, is_legacy) in self.validators.iter_mut().zip(&self.is_legacy) {
            if !is_legacy || validator.slashed || validator.withdrawable_epoch < epoch {
                continue;
            }
            if validator.exit_epoch == spec.far_future_epoch {
                validator.exit_epoch = epoch;
                validator.withdrawable_epoch = withdrawable_epoch;
            } else {
                validator.exit_epoch = validator.exit_epoch.min(epoch);
                validator.withdrawable_epoch = validator.withdrawable_epoch.max(withdrawable_epoch);
            }
        }
        Ok(())
    }

    /// The spec's `process_effective_balance_updates` of Izar.
    fn update_effective_balances(&mut self, spec: &ChainSpec) -> Result<(), Error> {
        let hysteresis_increment = spec
            .effective_balance_increment
            .safe_div(spec.hysteresis_quotient)?;
        let downward_threshold =
            hysteresis_increment.safe_mul(spec.hysteresis_downward_multiplier)?;
        let upward_threshold = hysteresis_increment.safe_mul(spec.hysteresis_upward_multiplier)?;
        for (validator, &balance) in self.validators.iter_mut().zip(&self.balances) {
            if balance.safe_add(downward_threshold)? < validator.effective_balance
                || validator.effective_balance.safe_add(upward_threshold)? < balance
            {
                validator.effective_balance = balance
                    .safe_sub(balance.safe_rem(spec.effective_balance_increment)?)?
                    .min(validator.max_effective_balance);
            }
        }
        Ok(())
    }

    fn validator(&self, index: usize) -> Result<&Validator, Error> {
        self.validators
            .get(index)
            .ok_or(Error::UnknownValidator(index))
    }

    fn validator_mut(&mut self, index: usize) -> Result<&mut Validator, Error> {
        self.validators
            .get_mut(index)
            .ok_or(Error::UnknownValidator(index))
    }

    fn balance(&self, index: usize) -> Result<u64, Error> {
        self.balances
            .get(index)
            .copied()
            .ok_or(Error::BalancesOutOfBounds(index))
    }

    fn balance_mut(&mut self, index: usize) -> Result<&mut u64, Error> {
        self.balances
            .get_mut(index)
            .ok_or(Error::BalancesOutOfBounds(index))
    }

    fn is_legacy(&self, index: usize) -> Result<bool, Error> {
        self.is_legacy
            .get(index)
            .copied()
            .ok_or(Error::UnknownValidator(index))
    }
}

/// `list` with a zero entry for each of `count` validators that the upgrade created.
fn with_new_validators<T: milhouse::Value + Default>(
    mut list: ProgressiveList<T>,
    count: usize,
) -> Result<ProgressiveList<T>, Error> {
    for _ in 0..count {
        list.push(T::default())?;
    }
    Ok(list)
}

/// The validator registrations whose latest write is at or before the finalized slot. Only these
/// count, so that branches with the same finalized checkpoint agree on every registered key.
fn finalized_registrations<E: EthSpec>(
    pre: &BeaconStateHeze<E>,
) -> impl Iterator<Item = &ValidatorPqRegistration> {
    let finalized_slot: Slot = pre
        .finalized_checkpoint
        .epoch
        .start_slot(E::slots_per_epoch());
    pre.validator_pq_registrations
        .iter()
        .filter(move |registration| registration.slot <= finalized_slot)
}

struct UpgradedBuilders {
    builders: Vec<Builder>,
    pending_payments: Vec<BuilderPendingPayment>,
    pending_withdrawals: Vec<BuilderPendingWithdrawal>,
}

/// The spec's `upgrade_builders_to_izar` and `process_builder_payments`. A builder without a
/// registration exits, and its pending payments that reached the quorum become withdrawals.
fn upgrade_builders<E: EthSpec>(
    pre: &BeaconStateHeze<E>,
    epoch: Epoch,
    builder_payment_quorum: u64,
    spec: &ChainSpec,
) -> Result<UpgradedBuilders, Error> {
    // The spec's `get_eligible_builder_pq_registrations`. Builder registrations count even if
    // they are not finalized.
    let not_exiting = pre
        .builders
        .iter()
        .filter(|builder| builder.withdrawable_epoch == spec.far_future_epoch)
        .map(|builder| builder.pubkey)
        .collect::<HashSet<PublicKeyBytes>>();
    let registered = pre
        .builder_pq_registrations
        .iter()
        .filter(|registration| not_exiting.contains(&registration.builder_pubkey))
        .map(|registration| (registration.builder_pubkey, registration.pq_data))
        .collect::<HashMap<_, _>>();

    let builders = pre
        .builders
        .iter()
        .map(|builder| {
            let (xmss_pubkey, withdrawable_epoch) = match registered.get(&builder.pubkey) {
                Some(pq_data) => (XmssPublicKey::from(pq_data.0), builder.withdrawable_epoch),
                None => (
                    compute_legacy_xmss_pubkey(&builder.pubkey),
                    builder.withdrawable_epoch.min(epoch),
                ),
            };
            Builder {
                pubkey: xmss_deposit_pubkey(&xmss_pubkey),
                withdrawable_epoch,
                ..builder.clone()
            }
        })
        .collect();

    let mut pending_payments = Vec::with_capacity(pre.builder_pending_payments.len());
    let mut pending_withdrawals = pre
        .builder_pending_withdrawals
        .iter()
        .cloned()
        .collect::<Vec<_>>();
    for payment in pre.builder_pending_payments.iter() {
        let withdrawal = &payment.withdrawal;
        if withdrawal.amount > 0 {
            let builder = pre
                .builders
                .get(withdrawal.builder_index as usize)
                .ok_or(Error::UnknownBuilder(withdrawal.builder_index))?;
            if !registered.contains_key(&builder.pubkey) {
                if payment.weight >= builder_payment_quorum {
                    pending_withdrawals.push(withdrawal.clone());
                }
                pending_payments.push(BuilderPendingPayment::default());
                continue;
            }
        }
        pending_payments.push(payment.clone());
    }

    Ok(UpgradedBuilders {
        builders,
        pending_payments,
        pending_withdrawals,
    })
}
