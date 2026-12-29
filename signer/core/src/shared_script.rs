//! BIP-67 key order and the SegWit v0 witness program of an approved wallet.

use crate::descriptor::{DescriptorSigner, ExtendedPublicKey, MAX_SIGNERS};
use crate::shared_wallet::SharedWallet;
use crate::{address, sha256, Curve, Refusal, Text};

const KEY_PUSH: u8 = 33;
const OP_1_MINUS_ONE: u8 = 0x50;
const OP_CHECKMULTISIG: u8 = 0xae;
const SCRIPT_SIZE: usize = 3 + 34 * MAX_SIGNERS;

pub struct WitnessScript {
    bytes: [u8; SCRIPT_SIZE],
    length: usize,
    /// This device's compressed public child in the witness script.
    pub own_key: [u8; 33],
}

impl WitnessScript {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..self.length]
    }

    pub fn program(&self) -> [u8; 34] {
        let mut script = [0; 34];
        script[1] = 32;
        script[2..].copy_from_slice(&sha256(self.bytes()));
        script
    }
}

impl SharedWallet<'_> {
    /// The test-network address at the given receiving index. Compare address zero on every
    /// signer before sharing it with anyone who will pay into this wallet.
    pub fn receiving_address<C: Curve>(&self, curve: &C, index: u32) -> Result<Text, Refusal> {
        address(&self.witness_script(curve, false, index)?.program())
    }

    /// The witness script of the approved wallet at this branch and index.
    pub fn witness_script<C: Curve>(
        &self,
        curve: &C,
        change: bool,
        index: u32,
    ) -> Result<WitnessScript, Refusal> {
        self.witness(curve, &self.branch(curve, change)?, index)
    }

    /// Derive one branch once for all the addresses for which it is needed.
    pub(crate) fn branch<C: Curve>(
        &self,
        curve: &C,
        change: bool,
    ) -> Result<[ExtendedPublicKey; MAX_SIGNERS], Refusal> {
        derive_branch(
            curve,
            &self.descriptor.signers[..self.descriptor.count],
            change,
        )
    }

    pub(crate) fn witness<C: Curve>(
        &self,
        curve: &C,
        branch: &[ExtendedPublicKey; MAX_SIGNERS],
        index: u32,
    ) -> Result<WitnessScript, Refusal> {
        let (required, count) = self.threshold();
        sorted_children(curve, &branch[..count], self.own, required, index)
    }
}

#[allow(clippy::needless_range_loop)] // The translation does not model enumerate.
fn derive_branch<C: Curve>(
    curve: &C,
    signers: &[DescriptorSigner],
    change: bool,
) -> Result<[ExtendedPublicKey; MAX_SIGNERS], Refusal> {
    let mut keys = [ExtendedPublicKey::EMPTY; MAX_SIGNERS];
    for i in 0..signers.len() {
        keys[i] = signers[i].key.child(curve, change as u32)?;
    }
    Ok(keys)
}

#[allow(clippy::needless_range_loop)]
pub(crate) fn sorted_children<C: Curve>(
    curve: &C,
    branch: &[ExtendedPublicKey],
    own: usize,
    required: u8,
    index: u32,
) -> Result<WitnessScript, Refusal> {
    let mut sorted = [[0; 33]; MAX_SIGNERS];
    let mut own_key = [0; 33];
    for i in 0..branch.len() {
        let key = branch[i].child(curve, index)?.point;
        if i == own {
            own_key = key;
        }
        insert(&mut sorted, i, key)?;
    }
    Ok(make_script(required, branch.len(), &sorted, own_key))
}

// Keep insertion bounded by the five keys, comparing their serialized bytes.
fn insert(
    sorted: &mut [[u8; 33]; MAX_SIGNERS],
    mut at: usize,
    key: [u8; 33],
) -> Result<(), Refusal> {
    while at > 0 {
        let previous = sorted[at - 1];
        if key == previous {
            return Err(Refusal::DuplicateSigner);
        }
        if !less(&key, &previous) {
            break;
        }
        sorted[at] = previous;
        at -= 1;
    }
    sorted[at] = key;
    Ok(())
}

fn less(left: &[u8; 33], right: &[u8; 33]) -> bool {
    for i in 0..33 {
        if left[i] != right[i] {
            return left[i] < right[i];
        }
    }
    false
}

#[allow(clippy::needless_range_loop)] // The translation cannot iterate over borrowed arrays.
fn make_script(
    required: u8,
    count: usize,
    sorted: &[[u8; 33]; MAX_SIGNERS],
    own_key: [u8; 33],
) -> WitnessScript {
    let mut bytes = [0; SCRIPT_SIZE];
    bytes[0] = OP_1_MINUS_ONE + required;
    let mut at = 1;
    for i in 0..count {
        let key = sorted[i];
        bytes[at] = KEY_PUSH;
        bytes[at + 1..at + 34].copy_from_slice(&key);
        at += 34;
    }
    bytes[at] = OP_1_MINUS_ONE + count as u8;
    bytes[at + 1] = OP_CHECKMULTISIG;
    WitnessScript {
        bytes,
        length: at + 2,
        own_key,
    }
}
