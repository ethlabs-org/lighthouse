use crate::{Bytes40, ForkName, Slot};
use bls::PublicKeyBytes;
use context_deserialize::context_deserialize;
use serde::{Deserialize, Serialize};
use ssz_derive::{Decode, Encode};
use ssz_types::FixedVector;
use tree_hash_derive::TreeHash;
use typenum::U80;

/// The latest PQ registration of a validator, which the upgrade to Izar reads (EIP-8483).
///
/// A registration whose `target_index` differs from its `validator_index` is a consolidation
/// into that target, and its `pq_data` is zero.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[derive(Debug, PartialEq, Eq, Hash, Clone, Serialize, Deserialize, Encode, Decode, TreeHash)]
#[context_deserialize(ForkName)]
pub struct ValidatorPqRegistration {
    #[serde(with = "serde_utils::quoted_u64")]
    pub validator_index: u64,
    #[serde(with = "ssz_types::serde_utils::hex_fixed_vec")]
    pub pq_data: FixedVector<u8, U80>,
    #[serde(with = "serde_utils::quoted_u64")]
    pub target_index: u64,
    #[serde(with = "super::requests::quoted_u16")]
    pub sweep_threshold: u16,
    /// The slot of the latest write to the registration.
    pub slot: Slot,
}

/// The latest PQ registration of the builder with the BLS public key `builder_pubkey`. Builder
/// indices are reusable, so registrations are not keyed by index.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[derive(Debug, PartialEq, Eq, Hash, Clone, Serialize, Deserialize, Encode, Decode, TreeHash)]
#[context_deserialize(ForkName)]
pub struct BuilderPqRegistration {
    pub builder_pubkey: PublicKeyBytes,
    pub pq_data: Bytes40,
    /// The slot of the latest write to the registration.
    pub slot: Slot,
}

#[cfg(test)]
mod tests {
    use super::*;

    mod validator {
        use super::*;
        ssz_and_tree_hash_tests!(ValidatorPqRegistration);
    }

    mod builder {
        use super::*;
        ssz_and_tree_hash_tests!(BuilderPqRegistration);
    }
}
