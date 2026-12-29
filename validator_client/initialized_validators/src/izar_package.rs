//! Devnet-only adapter for one local eth2-val-tools 0.25 validator package.
//! The manifest selects cache ranges. Only the supplied genesis authenticates the registry.
//! Sparse records are indexed by ERC-8517 account, not by validator index.
use super::{InitializedValidators, get_lockfile_path};
use account_utils::read_password;
use bls::PublicKeyBytes;
use eth2_keystore::PqKeystore;
use lockfile::Lockfile;
use serde::Deserialize;
use signing_method::{PqSeeds, PqSigner, PqValidatorIdentity, SigningMethod};
use std::collections::{HashMap, HashSet};
use std::fmt::Display;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::ops::RangeInclusive;
use std::path::Path;
use std::sync::Arc;
use tracing::info;
use types::{
    BeaconState, ChainSpec, EthSpec, ForkName, VrfRoot, XmssPublicKey, xmss_deposit_pubkey,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    leanvm: String,
    xmss_leaves: String,
    vrf_slots: String,
}

struct Windows {
    xmss: RangeInclusive<u32>,
    vrf: RangeInclusive<u32>,
}

/// The validator that an XMSS key signs for, as the genesis state has it.
#[derive(Clone)]
struct Registered {
    /// `None` if the client has to look the validator up.
    index: Option<usize>,
    vrf_root: VrfRoot,
    /// The public key that the client knows the validator by. A validator that starts before Izar
    /// keeps its BLS public key, so that its two keys share one slashing protection history.
    voting_pubkey: PublicKeyBytes,
}

/// The validators of `genesis` by the deposit encoding of their XMSS public keys: those of the
/// registry of an Izar state, or the PQ registrations of a Heze state.
fn registered_keys<E: EthSpec>(
    genesis: &BeaconState<E>,
) -> Result<HashMap<PublicKeyBytes, Registered>, String> {
    let mut registry = HashMap::with_capacity(genesis.validators().len());
    let mut insert = |name, registered| match registry.insert(name, registered) {
        Some(_) => Err("Duplicate XMSS key in genesis".to_string()),
        None => Ok(()),
    };
    if genesis.fork_name_unchecked().izar_enabled() {
        for index in 0..genesis.validators().len() {
            let key = genesis
                .get_validator_xmss_pubkey(index)
                .map_err(|e| format!("Invalid XMSS key at {index}: {e:?}"))?;
            let vrf_root = genesis
                .get_validator_vrf_root(index)
                .map_err(|e| format!("Invalid VRF root at {index}: {e:?}"))?;
            let voting_pubkey = xmss_deposit_pubkey(&key);
            insert(
                voting_pubkey,
                Registered {
                    index: Some(index),
                    vrf_root,
                    voting_pubkey,
                },
            )?;
        }
    } else {
        let registrations = genesis
            .validator_pq_registrations()
            .map_err(|e| format!("Invalid genesis registrations: {e:?}"))?;
        for registration in registrations {
            // A consolidation has no key.
            if registration.target_index != registration.validator_index {
                continue;
            }
            let index = registration.validator_index as usize;
            let (key, vrf_root) = registration
                .pq_data
                .split_first_chunk::<40>()
                .ok_or("Invalid PQ data in genesis")?;
            insert(
                xmss_deposit_pubkey(&XmssPublicKey::from(*key)),
                Registered {
                    index: Some(index),
                    vrf_root: VrfRoot::from_slice(vrf_root),
                    voting_pubkey: bls_pubkey(genesis, index)?,
                },
            )?;
        }
    }
    Ok(registry)
}

fn bls_pubkey<E: EthSpec>(
    genesis: &BeaconState<E>,
    index: usize,
) -> Result<PublicKeyBytes, String> {
    genesis
        .validators()
        .get(index)
        .map(|validator| validator.pubkey)
        .ok_or_else(|| format!("No validator {index} in genesis"))
}

/// The EIP-2334 voting key path of `account`.
fn bls_voting_path(account: u32) -> String {
    format!("m/12381/3600/{account}/0/0")
}

/// The account of an EIP-2334 voting key path.
fn bls_voting_account(path: &str) -> Option<u32> {
    let rest = path.strip_prefix("m/12381/3600/")?.strip_suffix("/0/0")?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    rest.parse().ok()
}

/// The validator of an Izar key that the genesis state has no registration for, found through
/// the BLS keystore of the same account: an Izar key and a BLS keystore of one mnemonic share
/// their account number. `bls_keys` are the voting public keys this client holds, with the paths
/// of their keystores. Returns the validator index, if the BLS key is in genesis, and the voting
/// public key, so that the BLS and Izar keys of the validator share one slashing protection
/// history. Refuses when the keystore paths cannot tell which BLS key is of this account.
fn unregistered_validator(
    key: &impl Display,
    account: u32,
    bls_keys: &[(PublicKeyBytes, Option<String>)],
    genesis_indices: &HashMap<PublicKeyBytes, usize>,
) -> Result<(Option<usize>, PublicKeyBytes), String> {
    let expected = bls_voting_path(account);
    let without_path = bls_keys
        .iter()
        .filter(|(_, path)| path.as_deref().and_then(bls_voting_account).is_none())
        .count();
    if without_path > 0 {
        return Err(format!(
            "Izar key {key} is not registered in genesis, so its validator is found through the \
             BLS keystore with path {expected}, but {without_path} BLS validators of this client \
             have no keystore with an EIP-2334 voting path. Write the path into each BLS \
             keystore, or register the key in genesis"
        ));
    }
    let mut matches = bls_keys
        .iter()
        .filter(|(_, path)| path.as_deref().and_then(bls_voting_account) == Some(account));
    let (pubkey, _) = matches.next().ok_or_else(|| {
        format!(
            "Izar key {key} is not registered in genesis and no BLS keystore has path {expected}. \
             Add the BLS keystore of account {account}, or remove the Izar key"
        )
    })?;
    if matches.next().is_some() {
        return Err(format!(
            "Izar key {key} is not registered in genesis and more than one BLS keystore has path \
             {expected}, for example from two mnemonics. Give this client the keys of one mnemonic"
        ));
    }
    Ok((genesis_indices.get(pubkey).copied(), *pubkey))
}

/// The validator that the Izar key `key`, named `pubkey` in the registry, of `account` signs for:
/// its index, its VRF root and the voting public key that the client knows it by. A key registered
/// in genesis keeps the validator of its registration. In a Heze genesis, a key without one is
/// matched by BLS keystore path and added to `registry`, with the VRF root of its `binding`
/// record; it is refused if that validator is registered in genesis with another Izar key.
#[allow(clippy::too_many_arguments)]
fn package_validator(
    registry: &mut HashMap<PublicKeyBytes, Registered>,
    registered_indices: &HashSet<usize>,
    heze_genesis: bool,
    key: &impl Display,
    pubkey: PublicKeyBytes,
    account: u32,
    binding: &[u8],
    bls_keys: &[(PublicKeyBytes, Option<String>)],
    genesis_indices: &HashMap<PublicKeyBytes, usize>,
) -> Result<(Option<usize>, VrfRoot, PublicKeyBytes), String> {
    if heze_genesis && !registry.contains_key(&pubkey) {
        // The key can still be registered, before the upgrade or after it. Until then the
        // genesis state does not say whose key it is, so the BLS keystore of the same account
        // does. A BLS key that is not in genesis is of a validator that joins later.
        let (index, voting_pubkey) =
            unregistered_validator(key, account, bls_keys, genesis_indices)?;
        if let Some(index) = index
            && registered_indices.contains(&index)
        {
            return Err(format!(
                "Izar key {key} is not registered in genesis, but validator {index}, whose BLS \
                 keystore has path {}, is registered with another Izar key. Remove this Izar \
                 key, or correct the path of that BLS keystore",
                bls_voting_path(account)
            ));
        }
        info!(
            %key,
            %voting_pubkey,
            ?index,
            "Matched an unregistered Izar key by BLS keystore path"
        );
        registry.insert(
            pubkey,
            Registered {
                index,
                vrf_root: VrfRoot::from_slice(binding.get(40..).ok_or("Short Izar key record")?),
                voting_pubkey,
            },
        );
    }
    let &Registered {
        index,
        vrf_root,
        voting_pubkey,
    } = registry
        .get(&pubkey)
        .ok_or_else(|| format!("Unregistered Izar key {key}"))?;
    Ok((index, vrf_root, voting_pubkey))
}

fn window(value: &str) -> Result<RangeInclusive<u32>, String> {
    if value == "full" {
        return Ok(0..=u32::MAX);
    }
    let (first, last) = value
        .split_once(':')
        .ok_or("Expected an inclusive first:last cache range")?;
    let first = first
        .parse::<u32>()
        .map_err(|_| "Invalid first cache index")?;
    let last = last
        .parse::<u32>()
        .map_err(|_| "Invalid last cache index")?;
    if first > last {
        return Err("Reversed cache range".into());
    }
    Ok(first..=last)
}

impl Manifest {
    fn windows(self) -> Result<Windows, String> {
        if !matches!(self.leanvm.as_str(), "0.25" | "0.25.0") {
            return Err("Regenerate the key package with leanVM 0.25".into());
        }
        Ok(Windows {
            xmss: window(&self.xmss_leaves)?,
            vrf: window(&self.vrf_slots)?,
        })
    }
}

impl Windows {
    fn xmss_record_len(&self) -> u64 {
        let nodes = u64::from(*self.xmss.end() / 1024 - *self.xmss.start() / 1024) + 1;
        8 + 20 * nodes
    }
    fn vrf_record_len(&self) -> u64 {
        let count = u64::from(*self.vrf.end()) - u64::from(*self.vrf.start()) + 1;
        let height = count.next_power_of_two().ilog2().div_ceil(2);
        let nodes = u64::from((*self.vrf.end() >> height) - (*self.vrf.start() >> height)) + 1;
        40 + 8 + 40 * nodes
    }
}

fn record(manifest: &Path, kind: &str, account: u32, len: u64) -> Result<Vec<u8>, String> {
    let path = manifest.with_extension(kind);
    let mut file = File::open(&path).map_err(|e| format!("Opening {path:?}: {e}"))?;
    let offset = u64::from(account)
        .checked_mul(len)
        .ok_or("Cache offset overflow")?;
    let mut bytes = vec![0; usize::try_from(len).map_err(|_| "Cache record length overflow")?];
    file.seek(SeekFrom::Start(offset))
        .and_then(|_| file.read_exact(&mut bytes))
        .map_err(|e| format!("Reading account {account} in {path:?}: {e}"))?;
    Ok(bytes)
}

impl InitializedValidators {
    /// Called on a blocking worker at startup, before slashing registration and duty scheduling.
    /// Consume self so a partial package never escapes after a failed import.
    pub fn with_izar_package<E: EthSpec>(
        mut self,
        manifest: &Path,
        genesis: &BeaconState<E>,
        spec: &ChainSpec,
    ) -> Result<Self, String> {
        let genesis_fork = genesis.fork_name_unchecked();
        if genesis.slot() != spec.genesis_slot
            || !genesis_fork.heze_enabled()
            || spec.fork_name_at_slot::<E>(spec.genesis_slot) != genesis_fork
            || !spec.is_izar_scheduled()
        {
            return Err(
                "Izar packages require a Heze or Izar genesis, and a scheduled Izar".into(),
            );
        }
        let dir = manifest.parent().ok_or("Missing manifest directory")?;
        let metadata: Manifest = serde_json::from_reader(
            File::open(manifest).map_err(|e| format!("Opening Izar manifest {manifest:?}: {e}"))?,
        )
        .map_err(|e| format!("Parsing Izar manifest: {e}"))?;
        let windows = metadata.windows()?;
        let mut registry = registered_keys(genesis)?;
        let registered_indices = registry
            .values()
            .filter_map(|registered| registered.index)
            .collect::<HashSet<_>>();
        let genesis_indices = genesis
            .validators()
            .iter()
            .enumerate()
            .map(|(index, validator)| (validator.pubkey, index))
            .collect::<HashMap<_, _>>();
        let bls_keys = self
            .validators
            .iter()
            .filter_map(|(pubkey, validator)| {
                let path = match validator.signing_method.as_deref()? {
                    SigningMethod::LocalKeystore {
                        voting_keystore, ..
                    } => voting_keystore.path(),
                    SigningMethod::Web3Signer { .. } => None,
                };
                Some((*pubkey, path))
            })
            .collect::<Vec<_>>();
        let mut count = 0;
        for entry in
            fs::read_dir(dir.join("keys")).map_err(|e| format!("Reading Izar keys: {e}"))?
        {
            let entry = entry.map_err(|e| format!("Reading Izar keystore directory: {e}"))?;
            if !entry.file_name().to_string_lossy().starts_with("0x") {
                continue;
            }
            let path = entry.path().join("voting-keystore.json");
            let lock = Lockfile::new(get_lockfile_path(&path).ok_or("Invalid Izar keystore path")?)
                .map_err(|e| format!("Locking Izar keystore {path:?}: {e:?}"))?;
            let keystore = PqKeystore::from_json_file(&path)
                .map_err(|e| format!("Invalid Izar keystore {path:?}: {e:?}"))?;
            let identity = PqValidatorIdentity::from_keystore(&keystore);
            let key = identity.xmss_public_key();
            if entry.file_name().to_string_lossy() != key.to_string() {
                return Err(format!("Wrong keystore directory for {key}"));
            }
            identity
                .check_network(spec.deposit_chain_id)
                .map_err(|e| format!("Invalid key path for {key}: {e:?}"))?;
            let account = identity
                .account_index()
                .ok_or("Izar package requires an ERC-8517 account path")?;
            let pubkey = identity.deposit_pubkey();
            let binding = record(manifest, "bin", account, 80)?;
            let (index, root, voting_pubkey) = package_validator(
                &mut registry,
                &registered_indices,
                genesis_fork == ForkName::Heze,
                &key,
                pubkey,
                account,
                &binding,
                &bls_keys,
                &genesis_indices,
            )?;
            if !binding.starts_with(key.as_bytes()) || !binding.ends_with(&root.0) {
                return Err(format!(
                    "Izar key package disagrees with genesis for account {account}"
                ));
            }
            let password = read_password(dir.join("secrets").join(entry.file_name()))
                .map_err(|e| format!("Reading password for {key}: {e}"))?;
            let seed = keystore
                .decrypt(password.as_bytes())
                .map_err(|_| format!("Failed to decrypt Izar key {key}"))?;
            let seeds = PqSeeds::from_validator_account_seed(&seed)
                .map_err(|_| format!("Failed to derive keys for {key}"))?;
            let mut signer = PqSigner::for_registry(
                identity,
                seeds,
                windows.xmss.clone(),
                windows.vrf.clone(),
                spec.deposit_chain_id,
                |pk| registry.get(pk).map(|registered| registered.vrf_root),
            )
            .map_err(|e| format!("Izar signer for {key}: {e:?}"))?;
            let xmss = record(manifest, "xmss", account, windows.xmss_record_len())?;
            signer
                .load_registered_xmss_cache(&xmss)
                .map_err(|_| format!("Invalid XMSS cache for {key}"))?;
            let vrf = record(manifest, "vrf", account, windows.vrf_record_len())?;
            let cache = vrf
                .strip_prefix(root.0.as_slice())
                .ok_or_else(|| format!("VRF cache root mismatch for {key}"))?;
            signer
                .load_registered_vrf_cache(cache)
                .map_err(|_| format!("Invalid VRF cache for {key}"))?;
            self.set_pq_signer(voting_pubkey, Arc::new(signer))
                .map_err(|e| format!("Registering {key}: {e:?}"))?;
            self.set_index(&voting_pubkey, index.map(|index| index as u64));
            self.izar_locks.push(lock);
            count += 1;
        }
        if count == 0 {
            return Err("No Izar keystores in package".into());
        }
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn manifest(version: &str, leaves: &str, slots: &str) -> Manifest {
        Manifest {
            leanvm: version.into(),
            xmss_leaves: leaves.into(),
            vrf_slots: slots.into(),
        }
    }

    #[test]
    fn rejects_stale_and_reversed_windows() {
        assert!(manifest("0.24", "0:1023", "0:4095").windows().is_err());
        assert!(manifest("0.25", "0:1023", "9:8").windows().is_err());
        assert!(manifest("0.25", "0:4294967296", "full").windows().is_err());
    }

    #[test]
    fn record_sizes_match_eth2_val_tools() {
        let w = manifest("0.25", "0:65535", "0:1048575").windows().unwrap();
        assert_eq!(w.xmss_record_len(), 1288);
        assert_eq!(w.vrf_record_len(), 41008);
        let w = manifest("0.25", "full", "full").windows().unwrap();
        assert_eq!(w.xmss_record_len(), 80 * 1024 * 1024 + 8);
        assert_eq!(w.vrf_record_len(), 40 * 65536 + 48);
        let w = manifest("0.25", "1023:1024", "1:4").windows().unwrap();
        assert_eq!(w.xmss_record_len(), 48);
        assert_eq!(w.vrf_record_len(), 168);
    }

    #[test]
    fn sparse_records_use_account_number() {
        use std::io::Write;
        let dir = tempfile::tempdir().unwrap();
        let manifest = dir.path().join("package.json");
        let mut file = File::create(manifest.with_extension("bin")).unwrap();
        file.seek(SeekFrom::Start(80 * 137)).unwrap();
        file.write_all(&[43; 80]).unwrap();
        assert_eq!(record(&manifest, "bin", 137, 80).unwrap(), vec![43; 80]);
        assert!(record(&manifest, "bin", 138, 80).is_err());
    }

    fn bls_key(n: u8) -> PublicKeyBytes {
        PublicKeyBytes::deserialize(&[n; 48]).unwrap()
    }

    /// BLS keystores as a client holds them: `(key, account)`, each with its voting path.
    fn keystores(keys: &[(PublicKeyBytes, u32)]) -> Vec<(PublicKeyBytes, Option<String>)> {
        keys.iter()
            .map(|(key, account)| (*key, Some(bls_voting_path(*account))))
            .collect()
    }

    fn genesis(keys: &[PublicKeyBytes]) -> HashMap<PublicKeyBytes, usize> {
        keys.iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect()
    }

    const KEY: &str = "0x49608a93";

    #[test]
    fn voting_paths() {
        assert_eq!(bls_voting_account("m/12381/3600/47/0/0"), Some(47));
        assert_eq!(bls_voting_account(&bls_voting_path(0)), Some(0));
        assert_eq!(bls_voting_account("m/12381/3600/47/0"), None);
        assert_eq!(bls_voting_account("m/12381/3600//0/0"), None);
        assert_eq!(bls_voting_account("m/12381/3600/+4/0/0"), None);
        assert_eq!(bls_voting_account(""), None);
    }

    /// Validators 0 to 3 are of mnemonic A, validators 4 to 7 of mnemonic B. The client of B
    /// holds B's keys, so B's account 0 is validator 4, not validator 0.
    #[test]
    fn second_mnemonic_matches_its_own_validator() {
        let a = (0..4).map(bls_key).collect::<Vec<_>>();
        let b = (100..104).map(bls_key).collect::<Vec<_>>();
        let genesis = genesis(&[a.clone(), b.clone()].concat());
        let client_b = keystores(&[(b[0], 0), (b[1], 1), (b[2], 2), (b[3], 3)]);
        assert_eq!(
            unregistered_validator(&KEY, 0, &client_b, &genesis),
            Ok((Some(4), b[0]))
        );
        assert_eq!(
            unregistered_validator(&KEY, 3, &client_b, &genesis),
            Ok((Some(7), b[3]))
        );

        // A client with the keys of both mnemonics holds two BLS keystores of account 0.
        let both = keystores(&[(a[0], 0), (a[1], 1), (b[0], 0), (b[1], 1)]);
        let error = unregistered_validator(&KEY, 0, &both, &genesis).unwrap_err();
        assert!(error.contains(KEY), "{error}");
        assert!(error.contains("more than one BLS keystore has path m/12381/3600/0/0/0"));
    }

    /// One client holds validators 0 and 1, but genesis has account 1's BLS key at index 0.
    #[test]
    fn swapped_validators_match_by_keystore() {
        let (account_0, account_1) = (bls_key(1), bls_key(2));
        let genesis = genesis(&[account_1, account_0]);
        let client = keystores(&[(account_0, 0), (account_1, 1)]);
        assert_eq!(
            unregistered_validator(&KEY, 0, &client, &genesis),
            Ok((Some(1), account_0))
        );
        assert_eq!(
            unregistered_validator(&KEY, 1, &client, &genesis),
            Ok((Some(0), account_1))
        );
    }

    /// A switch network leaves validator 47 of one mnemonic unregistered.
    #[test]
    fn one_mnemonic_in_validator_order_matches() {
        let keys = (0..64).map(bls_key).collect::<Vec<_>>();
        let client = keystores(&keys.iter().copied().zip(0..).collect::<Vec<_>>());
        assert_eq!(
            unregistered_validator(&KEY, 47, &client, &genesis(&keys)),
            Ok((Some(47), keys[47]))
        );
    }

    /// The decision that `with_izar_package` applies to each key: the name and index that the
    /// validator gets, and the VRF root its signer is bound to.
    #[test]
    fn package_validator_names_and_refusals() {
        let keys = (0..4).map(bls_key).collect::<Vec<_>>();
        let genesis = genesis(&keys);
        let (registered, unregistered) = (bls_key(200), bls_key(201));
        let registered_root = VrfRoot::from_slice(&[5; 40]);
        let registry = HashMap::from([(
            registered,
            Registered {
                index: Some(2),
                vrf_root: registered_root,
                voting_pubkey: keys[2],
            },
        )]);
        let registered_indices = HashSet::from([2]);
        let binding = [7; 80];
        let decide = |registry: &mut HashMap<_, _>, heze, pubkey, account, bls_keys: &[_]| {
            package_validator(
                registry,
                &registered_indices,
                heze,
                &KEY,
                pubkey,
                account,
                &binding,
                bls_keys,
                &genesis,
            )
        };
        let with_paths = keystores(&keys.iter().copied().zip(0..).collect::<Vec<_>>());
        let without_paths = keys.iter().map(|key| (*key, None)).collect::<Vec<_>>();

        // A key registered in genesis keeps its validator, also when no keystore has a path.
        let (index, root, name) = decide(
            &mut registry.clone(),
            true,
            registered,
            2,
            &without_paths[..],
        )
        .unwrap();
        assert_eq!((index, name, root.0), (Some(2), keys[2], [5; 40]));

        // An unregistered key gets the validator of its account's BLS keystore, under that BLS
        // key, with the VRF root of its record, and stays in the registry for the signer.
        let mut matched = registry.clone();
        let (index, root, name) =
            decide(&mut matched, true, unregistered, 3, &with_paths[..]).unwrap();
        assert_eq!((index, name, root.0), (Some(3), keys[3], [7; 40]));
        assert_eq!(matched.get(&unregistered).map(|r| r.index), Some(Some(3)));

        // The validator found is registered in genesis with another Izar key.
        let error = decide(
            &mut registry.clone(),
            true,
            unregistered,
            2,
            &with_paths[..],
        )
        .unwrap_err();
        assert!(error.contains(KEY), "{error}");
        assert!(error.contains("validator 2"), "{error}");
        assert!(
            error.contains("is registered with another Izar key"),
            "{error}"
        );

        // In an Izar genesis every key must be registered.
        let error = decide(
            &mut registry.clone(),
            false,
            unregistered,
            3,
            &with_paths[..],
        )
        .unwrap_err();
        assert!(error.contains("Unregistered Izar key"), "{error}");
    }

    /// A BLS key that is not in genesis is of a validator that joins later.
    #[test]
    fn later_validator_has_no_index() {
        let client = keystores(&[(bls_key(1), 0), (bls_key(9), 9)]);
        assert_eq!(
            unregistered_validator(&KEY, 9, &client, &genesis(&[bls_key(1)])),
            Ok((None, bls_key(9)))
        );
    }

    #[test]
    fn refuses_when_keystores_cannot_tell() {
        let keys = (0..64).map(bls_key).collect::<Vec<_>>();
        let genesis = genesis(&keys);
        // eth2-val-tools 0.25 writes an empty path.
        for missing in [None, Some(String::new())] {
            let mut client = keystores(&keys.iter().copied().zip(0..).collect::<Vec<_>>());
            client[3].1 = missing;
            let error = unregistered_validator(&KEY, 47, &client, &genesis).unwrap_err();
            assert!(error.contains(KEY), "{error}");
            assert!(error.contains("path m/12381/3600/47/0/0"), "{error}");
            assert!(
                error.contains("1 BLS validators of this client have no keystore with an EIP-2334"),
                "{error}"
            );
        }
        let client = keystores(&[(keys[0], 0), (keys[1], 1)]);
        let error = unregistered_validator(&KEY, 5, &client, &genesis).unwrap_err();
        assert!(error.contains(KEY), "{error}");
        assert!(error.contains("no BLS keystore has path m/12381/3600/5/0/0"));
    }
}
