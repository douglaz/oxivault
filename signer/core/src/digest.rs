//! What a signature commits to: the digests of BIP-143, for inputs that pay to a key hash (P2WPKH)
//! and signatures of type ALL, and of BIP-341 for key path DEFAULT.

use crate::hash::{hash160, sha256, Hasher};
use crate::keys::WalletKey;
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
    digest_with_code(
        transaction,
        i,
        (&[0x19, 0x76, 0xa9, 0x14], key_hash, &[0x88, 0xac]),
        amount,
    )
}

/// Shared wallet script code includes its CompactSize length.
pub(crate) fn witness_digest(
    transaction: UnsignedTransaction<'_>,
    i: usize,
    script: &[u8],
    amount: u64,
) -> Result<[u8; 32], Refusal> {
    if script.len() > 252 {
        return Err(Refusal::ScriptMismatch);
    }
    digest_with_code(transaction, i, (&[script.len() as u8], script, &[]), amount)
}

fn digest_with_code(
    transaction: UnsignedTransaction<'_>,
    i: usize,
    code: (&[u8], &[u8], &[u8]),
    amount: u64,
) -> Result<[u8; 32], Refusal> {
    let input = transaction.input(i)?;
    let mut hasher = Hasher::new(Sha256::new());
    hasher.update(&transaction.version().to_le_bytes());
    hasher.update(&sha256(&hash_prevouts(transaction)?));
    hasher.update(&sha256(&hash_sequence(transaction)?));
    hasher.update(&input.txid);
    hasher.update(&input.vout.to_le_bytes());
    hasher.update(code.0);
    hasher.update(code.1);
    hasher.update(code.2);
    hasher.update(&amount.to_le_bytes());
    hasher.update(&input.sequence.to_le_bytes());
    hasher.update(&sha256(&hash_outputs(transaction)?));
    hasher.update(&transaction.lock_time().to_le_bytes());
    hasher.update(&SIGHASH_ALL.to_le_bytes());
    Ok(hasher.finish_twice())
}

/// The signature commits to all inputs and all outputs.
pub(crate) const SIGHASH_ALL: u32 = 1;

/// PSBTv0 already contains this byte string. In PSBTv2 the two fields
/// can occur in either order, interleaved with unrelated fields.
fn hash_outputs(transaction: UnsignedTransaction<'_>) -> Result<[u8; 32], Refusal> {
    if !transaction.maps {
        return Ok(sha256(transaction.outputs));
    }
    let mut hasher = Hasher::new(Sha256::new());
    for i in 0..transaction.output_count() {
        let output = transaction.output(i)?;
        hasher.update(&output.amount.to_le_bytes());
        hash_length(&mut hasher, output.script.len() as u64);
        hasher.update(output.script);
    }
    Ok(hasher.finish())
}

fn hash_length(hasher: &mut Hasher<Sha256, 64>, length: u64) {
    if length < 0xfd {
        hasher.update(&[length as u8]);
    } else if length < 0x1_0000 {
        hasher.update(&[0xfd]);
        hasher.update(&(length as u16).to_le_bytes());
    } else if length < 0x1_0000_0000 {
        hasher.update(&[0xfe]);
        hasher.update(&(length as u32).to_le_bytes());
    } else {
        hasher.update(&[0xff]);
        hasher.update(&length.to_le_bytes());
    }
}

/// The hash of which outputs the inputs spend.
fn hash_prevouts(transaction: UnsignedTransaction<'_>) -> Result<[u8; 32], Refusal> {
    let mut hasher = Hasher::new(Sha256::new());
    for i in 0..transaction.input_count() {
        let input = transaction.input(i)?;
        hasher.update(&input.txid);
        hasher.update(&input.vout.to_le_bytes());
    }
    Ok(hasher.finish())
}

/// The hash of the sequence numbers.
fn hash_sequence(transaction: UnsignedTransaction<'_>) -> Result<[u8; 32], Refusal> {
    let mut hasher = Hasher::new(Sha256::new());
    for i in 0..transaction.input_count() {
        hasher.update(&transaction.input(i)?.sequence.to_le_bytes());
    }
    Ok(hasher.finish())
}

/// BIP-341, Common signature message. The two components that need the spent
/// outputs are computed once while the review checks them.
#[derive(Clone, Copy)]
pub(crate) struct SpentHashes {
    pub(crate) amounts: [u8; 32],
    pub(crate) scripts: [u8; 32],
}

pub(crate) struct SpentWriter {
    amounts: Hasher<Sha256, 64>,
    scripts: Hasher<Sha256, 64>,
}

impl SpentWriter {
    pub(crate) fn new() -> Self {
        Self {
            amounts: Hasher::new(Sha256::new()),
            scripts: Hasher::new(Sha256::new()),
        }
    }

    /// BIP-341, sha_amounts and sha_scriptpubkeys. Both supported scripts
    /// have one-byte CompactSize lengths. The owner check fixed their bytes.
    pub(crate) fn add(&mut self, amount: u64, key: &WalletKey) {
        self.amounts.update(&amount.to_le_bytes());
        if key.path.taproot {
            self.scripts.update(&[34]);
            self.scripts.update(&key.tap_script);
        } else {
            self.scripts.update(&[22, 0, 20]);
            self.scripts.update(&hash160(&key.public_key));
        }
    }

    pub(crate) fn finish(self) -> SpentHashes {
        SpentHashes {
            amounts: self.amounts.finish(),
            scripts: self.scripts.finish(),
        }
    }
}

/// BIP-341, Taproot key path spending signature validation. Epoch zero,
/// SIGHASH_DEFAULT, ext_flag zero and no annex.
pub(crate) fn tap_digest(
    transaction: UnsignedTransaction<'_>,
    index: u32,
    spent: &SpentHashes,
) -> Result<[u8; 32], Refusal> {
    let prefix = sha256(b"TapSighash");
    let mut msg = Hasher::new(Sha256::new());
    msg.update(&prefix);
    msg.update(&prefix);
    msg.update(&[0, 0]); // epoch, hash_type
    msg.update(&transaction.version().to_le_bytes());
    msg.update(&transaction.lock_time().to_le_bytes());
    msg.update(&hash_prevouts(transaction)?);
    msg.update(&spent.amounts);
    msg.update(&spent.scripts);
    msg.update(&hash_sequence(transaction)?);
    msg.update(&hash_outputs(transaction)?);
    msg.update(&[0]); // spend_type
    msg.update(&index.to_le_bytes());
    Ok(msg.finish())
}
