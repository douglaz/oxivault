//! What the comparisons share: official transactions, random ones, and names for the answers.
#![allow(dead_code)] // No comparison uses all of it.

use std::collections::{BTreeMap, BTreeSet};

use bitcoin::absolute::LockTime;
use bitcoin::consensus::{deserialize_partial, serialize};
use bitcoin::hex::FromHex;
use bitcoin::transaction::Version;
use bitcoin::{
    Amount, OutPoint, Psbt, ScriptBuf, Sequence, Transaction, TxIn, TxOut, VarInt, Witness,
};
use oxivault_signer_core::Refusal;

pub const MAX_MONEY: u128 = 21_000_000 * 100_000_000;

/// How often each answer came up.
pub type Tally = BTreeMap<String, usize>;

/// The refusal's name, as its declaration in the core spells it.
pub fn name(refusal: Refusal) -> String {
    macro_rules! names {
        ($($name:ident)*) => { match refusal { $(Refusal::$name => stringify!($name),)* } };
    }
    names!(
        Truncated TrailingBytes NonMinimalCompactSize NoInputs EmptyWitness TooManyInputs
        TooManyOutputs InputScriptNotEmpty NoOutputs DuplicateInput NoPreviousTransaction
        PreviousTransactionMismatch PreviousOutputMissing AmountTooLarge OutputsExceedInputs
        WitnessUtxoMismatch UnexpectedSighashType InputNotOurs TwoClaims UnexpectedPath
        KeyMismatch ScriptMismatch NotAPsbt TooManyFields DuplicateKey UnexpectedKeyData
        NoUnsignedTransaction MixedVersions MissingField FieldLength InvalidLock Modifiable UnknownPsbtVersion NoAddress OutOfRange Rejected
        KeySpaceTooSmall SignatureCount SignatureLength AlreadySigned OutputTooSmall
        UnknownWord WordCount WordChecksum NoWordCode PassphraseCharacter InvalidKey
        SignatureSpaceTooSmall BadSignature NotBbqr CodeNotPsbt CodeDamaged CodeOfOtherFile
        CodesTooLarge RelativeLock TimeLock WorthlessCoin
        DescriptorChecksum DescriptorForm DescriptorThreshold DescriptorOrigin
        DescriptorExtendedKey DuplicateSigner SignerMissing SignerRepeated WitnessScriptMissing OpenSharedWallet
        ApprovalFile ApprovalName
    )
    .into()
}

// ---- The maps of a PSBT file ----

const MAGIC: &[u8] = b"psbt\xff";
pub const UNSIGNED_TX: u8 = 0x00;
pub const VERSION: u8 = 0xfb;

/// Keys and values, in order.
pub type Map = Vec<(Vec<u8>, Vec<u8>)>;

/// What the core gave, which must not be a refusal.
pub fn accepted<T>(answer: Result<T, Refusal>) -> T {
    answer.unwrap_or_else(|refusal| panic!("refused: {}", name(refusal)))
}

pub fn number(rest: &mut &[u8]) -> Option<usize> {
    let (VarInt(n), used) = deserialize_partial(rest).ok()?;
    *rest = &rest[used..];
    usize::try_from(n).ok()
}

fn piece(rest: &mut &[u8]) -> Option<Vec<u8>> {
    let length = number(rest)?;
    let piece = rest.get(..length)?.to_vec();
    *rest = &rest[length..];
    Some(piece)
}

/// All maps of a file, whatever they hold.
pub fn split(file: &[u8]) -> Option<Vec<Map>> {
    let mut rest = file.strip_prefix(MAGIC)?;
    let mut maps = vec![];
    while !rest.is_empty() {
        let mut map = vec![];
        loop {
            let key = piece(&mut rest)?;
            if key.is_empty() {
                break;
            }
            map.push((key, piece(&mut rest)?));
        }
        maps.push(map);
    }
    Some(maps)
}

pub fn join(maps: &[Map]) -> Vec<u8> {
    let mut file = MAGIC.to_vec();
    for map in maps {
        for (key, value) in map {
            file.extend(serialize(key));
            file.extend(serialize(value));
        }
        file.push(0);
    }
    file
}

/// Whether every key type is a number in its shortest form. The crate reads only its first byte.
pub fn types_readable(map: &Map) -> bool {
    map.iter()
        .all(|(key, _)| number(&mut key.as_slice()).is_some())
}

/// BIP-370 types that bitcoin 0.32 treats as unknown in version 0.
pub fn v0_fields(maps: &[Map], inputs: usize) -> bool {
    maps.iter().enumerate().all(|(i, map)| {
        let excluded = if i == 0 {
            2..=6
        } else if i <= inputs {
            14..=18
        } else {
            3..=4
        };
        map.iter().all(|(key, _)| !excluded.contains(&key[0]))
    })
}

/// The transaction of a file that the core must accept.
pub fn expected(file: &[u8]) -> Option<Transaction> {
    let maps = split(file)?;
    for map in &maps {
        let keys: BTreeSet<_> = map.iter().map(|(key, _)| key).collect();
        if keys.len() != map.len() || map.len() > 40 || !types_readable(map) {
            return None;
        }
    }
    let original = maps;
    let mut maps = vec![Map::new(); original.len()];
    *maps.first_mut()? = original.first()?.clone();
    let global = maps.first_mut()?;
    global.retain(|(key, _)| [UNSIGNED_TX, VERSION].contains(&key[0]));

    let tx = Psbt::deserialize(&join(&maps)).ok()?.unsigned_tx;
    let within = maps.len() == 1 + tx.input.len() + tx.output.len()
        && (1..=64).contains(&tx.input.len())
        && tx.output.len() <= 64
        && v0_fields(&original, tx.input.len());
    within.then_some(tx)
}

pub fn official() -> Vec<Vec<u8>> {
    let mut found = Vec::new();
    for file in ["data/tx_valid.json", "data/tx_invalid.json"] {
        let rows: Vec<Vec<serde_json::Value>> =
            serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
        // Rows with one field are comments.
        for row in rows.iter().filter(|row| row.len() == 3) {
            found.push(Vec::from_hex(row[1].as_str().unwrap()).unwrap());
        }
    }
    assert!(found.len() > 150, "{} transactions", found.len());
    found
}

/// The transaction as it was before it was signed.
pub fn unsigned(tx: &Transaction) -> Transaction {
    let mut tx = tx.clone();
    for input in &mut tx.input {
        input.script_sig = ScriptBuf::new();
        input.witness = Witness::new();
    }
    tx
}

/// SplitMix64, so that a run can be repeated from its seed.
pub struct Random(pub u64);

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        core::array::from_fn(|_| self.next() as u8)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    pub fn script(&mut self) -> ScriptBuf {
        let length = match self.below(400) {
            0 => 0xffff,
            1 => 0x1_0000,
            2..=20 => 250 + self.below(6),
            _ => self.below(36),
        };
        ScriptBuf::from_bytes((0..length).map(|_| self.next() as u8).collect())
    }

    /// Mostly about 24 inputs or outputs at most, sometimes around the limit of 64.
    pub fn count(&mut self) -> usize {
        match self.below(40) {
            0 => 0,
            1 => 63 + self.below(3),
            2..=5 => self.below(24),
            _ => 1 + self.below(4),
        }
    }

    pub fn amount(&mut self) -> Amount {
        Amount::from_sat(match self.below(300) {
            0 => u64::MAX - self.below(3) as u64,
            1 => MAX_MONEY as u64 - 1 + self.below(3) as u64,
            2..=20 => 0,
            _ => self.next() % 1_000_000,
        })
    }

    pub fn output(&mut self) -> TxOut {
        TxOut {
            value: self.amount(),
            script_pubkey: self.script(),
        }
    }

    pub fn input(&mut self, previous_output: OutPoint) -> TxIn {
        TxIn {
            previous_output,
            script_sig: ScriptBuf::new(),
            sequence: Sequence(self.next() as u32),
            witness: Witness::new(),
        }
    }

    pub fn transaction(&mut self, input: Vec<TxIn>, output: Vec<TxOut>) -> Transaction {
        Transaction {
            version: Version(self.next() as i32),
            lock_time: LockTime::from_consensus(self.next() as u32),
            input,
            output,
        }
    }

    /// Damages a string of bytes a little.
    pub fn damage(&mut self, bytes: &mut Vec<u8>) {
        if bytes.is_empty() {
            return;
        }
        // The counts and lengths are near the front.
        let reach = if self.one_in(2) {
            bytes.len().min(50)
        } else {
            bytes.len()
        };
        let at = self.below(reach);
        match self.below(7) {
            0 => bytes.truncate(at),
            1 => bytes.push(self.next() as u8),
            2 => bytes.insert(at, self.next() as u8),
            3 => drop(bytes.remove(at)),
            4 => bytes[at] = [0, 1, 0xfc, 0xfd, 0xfe, 0xff][self.below(6)],
            // A count in a longer form than it needs.
            5 => drop(bytes.splice(at..=at, [0xfd, bytes[at], 0])),
            _ => bytes[at] ^= 1 << self.below(8),
        }
    }
}
