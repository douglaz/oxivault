//! The keys that a file is about.
//!
//! The file says which paths it wants the wallet to look at. The core derives those keys from the seed,
//! so nobody else has to be trusted with them.

use crate::curve::Curve;
use crate::derive::{KeyPath, Master};
use crate::keys::{claimed_path, Wallet, WalletKey, INPUT_KEY, OUTPUT_KEY};
use crate::psbt::Psbt;
use crate::Refusal;

/// Derives the key for each path that the file claims for this wallet, and writes it to `space`. Nothing
/// that was there before counts.
pub(crate) fn derive_claimed<'a, C: Curve>(
    curve: &C,
    master: &'a Master,
    file: Psbt<'_>,
    space: &'a mut [WalletKey],
) -> Result<Wallet<'a>, Refusal> {
    let count = derive_all(curve, master, file, space)?;
    Ok(Wallet {
        master,
        fingerprint: master.fingerprint(),
        keys: &space[..count],
    })
}

/// Returns how many keys there are.
fn derive_all<C: Curve>(
    curve: &C,
    master: &Master,
    file: Psbt<'_>,
    space: &mut [WalletKey],
) -> Result<usize, Refusal> {
    let mut count = 0;
    for i in 0..file.transaction().input_count() + file.transaction().output_count() {
        if let Some(path) = path_at(file, i, master.fingerprint())? {
            if count >= space.len() {
                return Err(Refusal::KeySpaceTooSmall);
            }
            space[count] = derive_one(curve, master, path)?;
            count += 1;
        }
    }
    Ok(count)
}

/// The path that the file claims for the input at position `i`. The outputs follow behind the inputs.
fn path_at(file: Psbt<'_>, i: usize, fingerprint: [u8; 4]) -> Result<Option<KeyPath>, Refusal> {
    let inputs = file.transaction().input_count();
    if i < inputs {
        claimed_path(file.input_map(i)?, INPUT_KEY, fingerprint)
    } else {
        claimed_path(file.output_map(i - inputs)?, OUTPUT_KEY, fingerprint)
    }
}

fn derive_one<C: Curve>(curve: &C, master: &Master, path: KeyPath) -> Result<WalletKey, Refusal> {
    let private = master.key(curve, path)?;
    let public_key = private.public_key(curve)?;
    let tap_script = if path.taproot {
        match crate::taproot::taproot_script(curve, &private.secret) {
            Some(script) => script,
            None => return Err(Refusal::InvalidKey),
        }
    } else {
        [0; 34]
    };
    Ok(WalletKey {
        path,
        public_key,
        tap_script,
    })
}
