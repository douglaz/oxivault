//! BIP-322 simple. Neither the outpoint nor any transaction fields come from the caller.

use crate::hash::{hash160, hash256, sha256, Hasher};
use crate::sha256::Sha256;
use crate::{tagged_hash, WalletKey};

/// One output of zero satoshis with a one-byte OP_RETURN script.
const OUTPUT: [u8; 10] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0x6a];

/// The ID of to_spend and the ALL digest of input zero of to_sign.
/// The ID is in wire order, for comparison with the outpoint in a message PSBT.
pub fn message_digest(text: &[u8], key: &WalletKey) -> ([u8; 32], [u8; 32]) {
    let commitment = tagged_hash(b"BIP0322-signed-message", text);
    if key.path.taproot {
        let id = to_spend(&commitment, &[34], &key.tap_script);
        (id, taproot(&id, &key.tap_script))
    } else {
        let pkh = hash160(&key.public_key);
        let id = to_spend(&commitment, &[22, 0, 20], &pkh);
        (id, segwit(&id, &pkh))
    }
}

/// The script is split just before the public key hash or the Taproot script.
fn to_spend(commitment: &[u8; 32], prefix: &[u8], challenge: &[u8]) -> [u8; 32] {
    let mut tx = Hasher::new(Sha256::new());
    tx.update(&[0, 0, 0, 0, 1]); // version, input count
    tx.update(&[0; 32]);
    tx.update(&[0xff, 0xff, 0xff, 0xff, 34, 0, 32]); // null index, script length, OP_0 PUSH32
    tx.update(commitment);
    tx.update(&[0, 0, 0, 0, 1]); // sequence, output count
    tx.update(&[0; 8]);
    tx.update(prefix);
    tx.update(challenge);
    tx.update(&[0; 4]); // lock time
    tx.finish_twice()
}

fn prevouts(id: &[u8; 32]) -> [u8; 32] {
    let mut h = Hasher::new(Sha256::new());
    h.update(id);
    h.update(&[0; 4]);
    h.finish()
}

/// BIP-143, P2WPKH with SIGHASH_ALL.
fn segwit(id: &[u8; 32], pkh: &[u8; 20]) -> [u8; 32] {
    let mut h = Hasher::new(Sha256::new());
    h.update(&[0; 4]);
    h.update(&sha256(&prevouts(id)));
    h.update(&hash256(&[0; 4]));
    h.update(id);
    h.update(&[0; 4]);
    h.update(&[25, 0x76, 0xa9, 20]);
    h.update(pkh);
    h.update(&[0x88, 0xac]);
    h.update(&[0; 12]); // amount, sequence
    h.update(&hash256(&OUTPUT));
    h.update(&[0; 4]);
    h.update(&[1, 0, 0, 0]);
    h.finish_twice()
}

/// BIP-341, key path. Sparrow requests explicit ALL even for Taproot.
fn taproot(id: &[u8; 32], script: &[u8; 34]) -> [u8; 32] {
    let mut scripts = Hasher::new(Sha256::new());
    scripts.update(&[34]);
    scripts.update(script);
    let tag = sha256(b"TapSighash");
    let mut h = Hasher::new(Sha256::new());
    h.update(&tag);
    h.update(&tag);
    h.update(&[0, 1]); // epoch, hash type
    h.update(&[0; 8]); // version, lock time
    h.update(&prevouts(id));
    h.update(&sha256(&[0; 8]));
    h.update(&scripts.finish());
    h.update(&sha256(&[0; 4]));
    h.update(&sha256(&OUTPUT));
    h.update(&[0; 5]); // spend type, input index
    h.finish()
}
