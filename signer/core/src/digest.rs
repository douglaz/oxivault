//! What a signature commits to: the digests of BIP-143, for inputs that pay to a key hash (P2WPKH)
//! and signatures of type ALL.

use crate::hash::{hash256, Hasher};
use crate::sha256::Sha256;
use crate::unsigned::UnsignedTransaction;
use crate::Refusal;

/// The digest for input `i`, which spends `amount` satoshis from the key with this hash.
pub(crate) fn digest(
    transaction: UnsignedTransaction<'_>,
    i: usize,
    key_hash: &[u8],
    amount: u64,
) -> Result<[u8; 32], Refusal> {
    let input = transaction.input(i)?;
    let mut hasher = Hasher::new(Sha256::new());
    hasher.update(&transaction.version().to_le_bytes());
    hasher.update(&hash_prevouts(transaction)?);
    hasher.update(&hash_sequence(transaction)?);
    hasher.update(&input.txid);
    hasher.update(&input.vout.to_le_bytes());
    // The script that BIP-143 puts in the place of the witness program, after its length.
    hasher.update(&[0x19, 0x76, 0xa9, 0x14]);
    hasher.update(key_hash);
    hasher.update(&[0x88, 0xac]);
    hasher.update(&amount.to_le_bytes());
    hasher.update(&input.sequence.to_le_bytes());
    hasher.update(&hash256(transaction.output_bytes()));
    hasher.update(&transaction.lock_time().to_le_bytes());
    hasher.update(&SIGHASH_ALL.to_le_bytes());
    Ok(hasher.finish_twice())
}

/// The signature commits to all inputs and all outputs.
pub(crate) const SIGHASH_ALL: u32 = 1;

/// The hash of which outputs the inputs spend.
fn hash_prevouts(transaction: UnsignedTransaction<'_>) -> Result<[u8; 32], Refusal> {
    let mut hasher = Hasher::new(Sha256::new());
    for i in 0..transaction.input_count() {
        let input = transaction.input(i)?;
        hasher.update(&input.txid);
        hasher.update(&input.vout.to_le_bytes());
    }
    Ok(hasher.finish_twice())
}

/// The hash of the sequence numbers.
fn hash_sequence(transaction: UnsignedTransaction<'_>) -> Result<[u8; 32], Refusal> {
    let mut hasher = Hasher::new(Sha256::new());
    for i in 0..transaction.input_count() {
        hasher.update(&transaction.input(i)?.sequence.to_le_bytes());
    }
    Ok(hasher.finish_twice())
}
