//! The PQ registrations of Heze (EIP-8483), which the upgrade to Izar reads.

use super::errors::BlockProcessingError;
use bls::PublicKeyBytes;
use ssz_types::FixedVector;
use std::collections::HashMap;
use types::{
    BeaconState, BeaconStateError, BuilderPqRegistration, BuilderPqRegistrationRequest, ChainSpec,
    EthSpec, Hash256, ValidatorPqRegistration, ValidatorPqRegistrationRequest,
};

/// The length of the XMSS public key at the start of the PQ data of a registration.
const PQ_PUBKEY_LEN: usize = 40;

/// Where the registrations of a state are, so that a block full of requests scans the list of
/// registrations once and not once for each request.
#[derive(Default)]
struct RegistrationIndex {
    /// The position in the list of the registration of a validator.
    positions: HashMap<u64, usize>,
    /// The validator that registered an XMSS public key. Consolidations have no key.
    owners: HashMap<Vec<u8>, u64>,
}

impl RegistrationIndex {
    fn new<E: EthSpec>(state: &BeaconState<E>) -> Result<Self, BeaconStateError> {
        let mut index = Self::default();
        for (position, registration) in state.validator_pq_registrations()?.iter().enumerate() {
            index
                .positions
                .insert(registration.validator_index, position);
            index.insert_owner(registration);
        }
        Ok(index)
    }

    fn insert_owner(&mut self, registration: &ValidatorPqRegistration) {
        if registration.target_index == registration.validator_index {
            self.owners.insert(
                pq_pubkey(&registration.pq_data).to_vec(),
                registration.validator_index,
            );
        }
    }
}

fn pq_pubkey(pq_data: &[u8]) -> &[u8] {
    pq_data.get(..PQ_PUBKEY_LEN).unwrap_or(pq_data)
}

/// Spec: `process_validator_pq_registration_request`, for each of `requests`.
///
/// The pubkey cache of `state` must be up to date.
pub fn process_validator_pq_registration_requests<E: EthSpec>(
    state: &mut BeaconState<E>,
    requests: &[ValidatorPqRegistrationRequest],
    spec: &ChainSpec,
) -> Result<(), BlockProcessingError> {
    if requests.is_empty() {
        return Ok(());
    }
    let mut index = RegistrationIndex::new(state)?;
    for request in requests {
        // Invalid requests are ignored.
        let Some(registration) = validate_validator_request(state, &index, request, spec)? else {
            continue;
        };
        index.insert_owner(&registration);
        let registrations = state.validator_pq_registrations_mut()?;
        if let Some(position) = index.positions.get(&registration.validator_index) {
            let existing = registrations
                .get_mut(*position)
                .ok_or(BeaconStateError::PqRegistrationOutOfBounds(*position))?;
            // The key that this overwrites is free again, unless the request repeats it.
            if pq_pubkey(&existing.pq_data) != pq_pubkey(&registration.pq_data) {
                index.owners.remove(pq_pubkey(&existing.pq_data));
            }
            *existing = registration;
        } else {
            index
                .positions
                .insert(registration.validator_index, registrations.len());
            registrations.push(registration)?;
        }
    }
    Ok(())
}

/// The registration that `request` makes, or `None` if the request is invalid.
fn validate_validator_request<E: EthSpec>(
    state: &BeaconState<E>,
    index: &RegistrationIndex,
    request: &ValidatorPqRegistrationRequest,
    spec: &ChainSpec,
) -> Result<Option<ValidatorPqRegistration>, BlockProcessingError> {
    let Some(validator_index) = state.pubkey_cache().get(&request.validator_pubkey) else {
        return Ok(None);
    };
    let validator = state.get_validator(validator_index)?;
    let validator_index = validator_index as u64;

    // Verify the validator has not initiated an exit, and that the request comes from its
    // execution withdrawal address.
    if validator.exit_epoch != spec.far_future_epoch
        || !validator.has_execution_withdrawal_credential(spec)
        || validator.get_execution_withdrawal_address(spec) != Some(request.source_address)
    {
        return Ok(None);
    }

    let (consolidation_prefix, target_pubkey) = request.pq_data.split_at(32);
    let (target_index, pq_data) = if consolidation_prefix != Hash256::ZERO.as_slice() {
        // Verify that no other validator registered the public key.
        if index
            .owners
            .get(pq_pubkey(&request.pq_data))
            .is_some_and(|owner| *owner != validator_index)
        {
            return Ok(None);
        }
        (validator_index, request.pq_data.clone())
    } else {
        // The request is a consolidation into the validator with the BLS key `target_pubkey`.
        let Some(target_index) = PublicKeyBytes::deserialize(target_pubkey)
            .ok()
            .and_then(|pubkey| state.pubkey_cache().get(&pubkey))
        else {
            return Ok(None);
        };
        let target = state.get_validator(target_index)?;
        let target_index = target_index as u64;

        // Verify the target is another validator that is active, has not initiated an exit and
        // has registered for itself.
        let is_target_registered = match index.positions.get(&target_index) {
            Some(position) => state
                .validator_pq_registrations()?
                .get(*position)
                .is_some_and(|registration| registration.target_index == target_index),
            None => false,
        };
        if target_index == validator_index
            || request.sweep_threshold != 0
            || !target.is_active_at(state.current_epoch())
            || target.exit_epoch != spec.far_future_epoch
            || !is_target_registered
        {
            return Ok(None);
        }
        (target_index, FixedVector::default())
    };

    Ok(Some(ValidatorPqRegistration {
        validator_index,
        pq_data,
        target_index,
        sweep_threshold: request.sweep_threshold,
        slot: state.slot(),
    }))
}

/// Spec: `process_builder_pq_registration_request`, for each of `requests`.
pub fn process_builder_pq_registration_requests<E: EthSpec>(
    state: &mut BeaconState<E>,
    requests: &[BuilderPqRegistrationRequest],
    spec: &ChainSpec,
) -> Result<(), BlockProcessingError> {
    for request in requests {
        process_builder_pq_registration_request(state, request, spec)?;
    }
    Ok(())
}

/// Spec: `process_builder_pq_registration_request`.
///
/// Invalid requests are ignored.
fn process_builder_pq_registration_request<E: EthSpec>(
    state: &mut BeaconState<E>,
    request: &BuilderPqRegistrationRequest,
    spec: &ChainSpec,
) -> Result<(), BlockProcessingError> {
    let Some(builder) = state
        .builders()?
        .iter()
        .find(|builder| builder.pubkey == request.builder_pubkey)
    else {
        return Ok(());
    };

    // Verify the builder has not initiated an exit
    if builder.withdrawable_epoch != spec.far_future_epoch {
        return Ok(());
    }
    // Verify the request comes from the builder's execution address
    if builder.execution_address != request.source_address {
        return Ok(());
    }

    let slot = state.slot();
    let registrations = state.builder_pq_registrations_mut()?;

    // Verify the PQ data is not already registered, and find any existing registration for this
    // builder
    let mut existing_registration = None;
    for (i, registration) in registrations.iter().enumerate() {
        if registration.pq_data == request.pq_data {
            return Ok(());
        }
        if registration.builder_pubkey == request.builder_pubkey {
            existing_registration = Some(i);
        }
    }

    if let Some(i) = existing_registration {
        let registration = registrations
            .get_mut(i)
            .ok_or(BeaconStateError::PqRegistrationOutOfBounds(i))?;
        registration.pq_data = request.pq_data;
        registration.slot = slot;
    } else {
        registrations.push(BuilderPqRegistration {
            builder_pubkey: request.builder_pubkey,
            pq_data: request.pq_data,
            slot,
        })?;
    }

    Ok(())
}
