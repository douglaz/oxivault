//! What the user is shown, and what may be signed once they approve it.

use crate::address::address;
use crate::change::ChangeLimit;
use crate::claims::derive_claimed;
use crate::curve::Curve;
use crate::derive::{KeyPath, Master};
use crate::digest::{digest, tap_digest, SpentHashes, SpentWriter, SIGHASH_ALL};
use crate::hash::hash160;
use crate::keys::{owner, Wallet, WalletKey, INPUT_KEY, OUTPUT_KEY};
use crate::money;
use crate::psbt::{find, Psbt};
use crate::signed::{self, Signature};
use crate::signing::sign_all;
use crate::transactions::{previous_output, read_output};
use crate::wire::Reader;
use crate::{Input, Output, Refusal, Text, UnsignedTransaction};

// Key types of the inputs' maps.
const TAP_INTERNAL_KEY: u64 = 0x17;
const PREVIOUS_TRANSACTION: u64 = 0x00;
const WITNESS_UTXO: u64 = 0x01;
const SIGHASH_TYPE: u64 = 0x03;

const OP_RETURN: u8 = 0x6a;

/// The user's answer to a review.
pub(crate) enum Decision {
    Approve,
    /// A session just ends when the user cancels. Only the proofs and the tests ask what this gives.
    #[cfg_attr(not(test), allow(dead_code))]
    Reject,
}

/// One output, as the user must see it.
#[derive(Clone, Copy)]
pub struct Shown<'a> {
    pub amount: u64,
    pub destination: Destination<'a>,
}

/// Where an output goes.
#[derive(Clone, Copy)]
pub enum Destination<'a> {
    /// Back to the wallet, as change: in the account of the inputs, and close to their indexes.
    Change(KeyPath),
    /// To another address of the wallet: a payment to ourselves. The user must see its path.
    OwnAddress(KeyPath, Text),
    /// To somebody else.
    Address(Text),
    /// To nobody: the script holds data after `OP_RETURN`.
    Data(&'a [u8]),
}

/// A checked file and what the user must be shown about it. Only [`Review::new`] makes one.
///
/// It holds no copy of anything. What it returns is read from the caller's file each time.
pub struct Review<'a> {
    file: Psbt<'a>,
    wallet: Wallet<'a>,
    limit: ChangeLimit,
    fee: u64,
    to_others: u64,
    to_ourselves: u64,
    payments: u64,
    has_payment: bool,
    has_own: bool,
    lock_height: u32,
    delay: u32,
    hashes: SpentHashes,
}

impl<'a> Review<'a> {
    /// Checks everything. One false statement in the file about this wallet or about an amount
    /// refuses it.
    ///
    /// The core derives the keys of the wallet that the file is about, and keeps them in `space` while the
    /// review lasts. One for each input and each output is always enough.
    #[inline(never)]
    pub fn new<C: Curve>(
        curve: &C,
        master: &'a Master,
        file: Psbt<'a>,
        space: &'a mut [WalletKey],
    ) -> Result<Self, Refusal> {
        let wallet = derive_claimed(curve, master, file, space)?;
        Self::check(file, wallet)
    }

    pub(crate) fn check(file: Psbt<'a>, wallet: Wallet<'a>) -> Result<Self, Refusal> {
        if file.transaction().output_count() == 0 {
            return Err(Refusal::NoOutputs);
        }
        refuse_duplicates(file.transaction())?;
        let (lock_height, delay) = check_locks(file.transaction())?;
        check_funding(file)?;
        let (total_in, limit, hashes) = total_spent(file, wallet)?;
        let totals = total_outputs(file, wallet, limit)?;
        if totals.all > total_in {
            return Err(Refusal::OutputsExceedInputs);
        }
        Ok(Review {
            file,
            wallet,
            limit,
            fee: total_in - totals.all,
            to_others: totals.to_others,
            to_ourselves: totals.to_ourselves,
            payments: totals.payments,
            has_payment: totals.has_payment,
            has_own: totals.has_own,
            lock_height,
            delay,
            hashes,
        })
    }

    pub fn output_count(&self) -> usize {
        self.file.transaction().output_count()
    }

    /// The output at position `i`, counted from 0. The user must see all of them, and may be told of
    /// [`Destination::Change`] in fewer words.
    pub fn output(&self, i: usize) -> Result<Shown<'a>, Refusal> {
        shown(self.file, self.wallet, self.limit, i)
    }

    pub fn fee(&self) -> u64 {
        self.fee
    }

    /// What the outputs to somebody else are worth, and those with data. This leaves the wallet, as the
    /// fee does.
    pub fn total_to_others(&self) -> u64 {
        self.to_others
    }

    /// What the outputs to our own addresses are worth that are not change.
    pub fn total_to_ourselves(&self) -> u64 {
        self.to_ourselves
    }

    /// What the pages are made of.
    pub(crate) fn facts(&self) -> Facts<'a> {
        Facts {
            file: self.file,
            wallet: self.wallet,
            limit: self.limit,
            fee: self.fee,
            to_others: self.to_others,
            to_ourselves: self.to_ourselves,
            payments: self.payments,
            has_payment: self.has_payment,
            has_own: self.has_own,
            lock_height: self.lock_height,
            delay: self.delay,
        }
    }

    /// The only way to a [`SigningRequest`]. It uses the review up. Outside of this crate only a
    /// [`Session`](crate::Session) can take it, after the last page.
    pub(crate) fn decide(self, decision: Decision) -> Result<SigningRequest<'a>, Refusal> {
        match decision {
            Decision::Approve => Ok(SigningRequest {
                file: self.file,
                wallet: self.wallet,
                hashes: self.hashes,
            }),
            Decision::Reject => Err(Refusal::Rejected),
        }
    }
}

/// What the pages are made of: the same as a [`Review`], but it can be copied and not approved.
#[derive(Clone, Copy)]
pub(crate) struct Facts<'a> {
    pub(crate) file: Psbt<'a>,
    pub(crate) wallet: Wallet<'a>,
    pub(crate) limit: ChangeLimit,
    pub(crate) fee: u64,
    pub(crate) to_others: u64,
    pub(crate) to_ourselves: u64,
    pub(crate) payments: u64,
    pub(crate) has_payment: bool,
    pub(crate) has_own: bool,
    pub(crate) lock_height: u32,
    pub(crate) delay: u32,
}

/// Permission to sign one transaction. Only [`Review::decide`] makes one.
pub struct SigningRequest<'a> {
    hashes: SpentHashes,
    file: Psbt<'a>,
    wallet: Wallet<'a>,
}

/// One signature over `digest`: ECDSA for SegWit v0 or Schnorr for Taproot.
pub struct ToSign {
    pub key: WalletKey,
    pub digest: [u8; 32],
}

impl SigningRequest<'_> {
    pub fn input_count(&self) -> usize {
        self.file.transaction().input_count()
    }

    /// What to sign for the input at position `i`, counted from 0.
    pub fn to_sign(&self, i: usize) -> Result<ToSign, Refusal> {
        to_sign(self.file, self.wallet, &self.hashes, i)
    }

    /// Signs each input, and writes the file with the signatures to `out`. Nothing else in the file
    /// changes. Returns its length.
    ///
    /// Before anything is written, `curve` has verified every signature with the wallet's public key. If
    /// it refuses one, `out` stays as it was. After another refusal, `out` holds nothing of use.
    ///
    /// `space` holds the signatures. It needs one place for each input.
    // Keep derived secrets below the caller so its stack wipe reaches them.
    #[inline(never)]
    pub fn sign<C: Curve>(
        &self,
        curve: &C,
        space: &mut [Signature],
        out: &mut [u8],
    ) -> Result<usize, Refusal> {
        sign_all(curve, self.file, self.wallet, &self.hashes, space)?;
        signed::write(self.file, self.wallet, &space[..self.input_count()], out)
    }
}

pub(crate) fn to_sign(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    hashes: &SpentHashes,
    i: usize,
) -> Result<ToSign, Refusal> {
    let spent = spent(file, wallet, i)?;
    if spent.key.path.taproot {
        return Ok(ToSign {
            key: spent.key,
            digest: tap_digest(file.transaction(), i as u32, hashes)?,
        });
    }
    let key_hash = hash160(&spent.key.public_key);
    Ok(ToSign {
        key: spent.key,
        digest: digest(file.transaction(), i, &key_hash, spent.amount)?,
    })
}

/// What an input spends: an amount that belongs to a key of the wallet.
pub(crate) struct Spent {
    amount: u64,
    pub(crate) key: WalletKey,
}

/// Looks up what the input at position `i` spends, and checks what the file says about it.
pub(crate) fn spent(file: Psbt<'_>, wallet: Wallet<'_>, i: usize) -> Result<Spent, Refusal> {
    let input = file.transaction().input(i)?;
    let map = file.input_map(i)?;
    let output = funding(map, input)?;
    let requested = find(map, SIGHASH_TYPE)?;
    match owner(map, INPUT_KEY, output.script, wallet)? {
        Some(key) => {
            check_sighash_type(requested, expected_type(key.path.taproot))?;
            Ok(Spent {
                amount: output.amount,
                key,
            })
        }
        None => Err(Refusal::InputNotOurs),
    }
}

/// BIP-143 signatures stand alone, so require every previous transaction unless all
/// inputs claim Taproot (ownership is checked later). If both checks fail, the
/// refusal reports the second failure, which can differ from the first.
fn check_funding(file: Psbt<'_>) -> Result<(), Refusal> {
    match require_all(file, PREVIOUS_TRANSACTION) {
        Ok(()) => Ok(()),
        Err(_) => require_all(file, TAP_INTERNAL_KEY),
    }
}

fn require_all(file: Psbt<'_>, kind: u64) -> Result<(), Refusal> {
    for i in 0..file.transaction().input_count() {
        match find(file.input_map(i)?, kind)? {
            Some(_) => {}
            None => return Err(Refusal::NoPreviousTransaction),
        }
    }
    Ok(())
}

/// The coin that an input spends, for single-key and shared wallets. The signature for a coin of zero
/// could be a BIP-322 proof for a message that no page of a payment shows.
pub(crate) fn funding(map: &[u8], input: Input) -> Result<Output<'_>, Refusal> {
    let output = spent_output(map, input)?;
    if output.amount == 0 {
        return Err(Refusal::WorthlessCoin);
    }
    Ok(output)
}

/// BIP-174 inputs. Always check a supplied transaction, even if the
/// signature would make a false standalone output unusable.
fn spent_output(map: &[u8], input: Input) -> Result<Output<'_>, Refusal> {
    match find(map, PREVIOUS_TRANSACTION)? {
        Some(previous) => {
            let (txid, output) = previous_output(previous, input.vout)?;
            if txid != input.txid {
                return Err(Refusal::PreviousTransactionMismatch);
            }
            check_witness_utxo(find(map, WITNESS_UTXO)?, output)?;
            Ok(output)
        }
        None => match find(map, WITNESS_UTXO)? {
            Some(bytes) => {
                let mut reader = Reader::new(bytes);
                let output = read_output(&mut reader)?;
                reader.finish()?;
                Ok(output)
            }
            None => Err(Refusal::NoPreviousTransaction),
        },
    }
}

/// The file may repeat the output that an input spends, but not contradict the previous
/// transaction.
fn check_witness_utxo(value: Option<&[u8]>, spent: Output<'_>) -> Result<(), Refusal> {
    match value {
        None => Ok(()),
        Some(value) => {
            let mut reader = Reader::new(value);
            let output = read_output(&mut reader)?;
            reader.finish()?;
            if output.amount != spent.amount || output.script != spent.script {
                return Err(Refusal::WitnessUtxoMismatch);
            }
            Ok(())
        }
    }
}

/// BIP-341 DEFAULT on the key path, BIP-143 ALL on P2WPKH.
fn expected_type(taproot: bool) -> u32 {
    if taproot {
        0
    } else {
        SIGHASH_ALL
    }
}

/// BIP-174, PSBT_IN_SIGHASH_TYPE, exactly four bytes when present.
pub(crate) fn check_sighash_type(value: Option<&[u8]>, expected: u32) -> Result<(), Refusal> {
    match value {
        None => Ok(()),
        Some(value) => {
            let mut reader = Reader::new(value);
            let sighash_type = reader.u32()?;
            reader.finish()?;
            if sighash_type != expected {
                return Err(Refusal::UnexpectedSighashType);
            }
            Ok(())
        }
    }
}

/// The output at position `i` and where it goes.
pub(crate) fn shown<'a>(
    file: Psbt<'a>,
    wallet: Wallet<'_>,
    limit: ChangeLimit,
    i: usize,
) -> Result<Shown<'a>, Refusal> {
    let output = file.transaction().output(i)?;
    let map = file.output_map(i)?;
    let destination = match owner(map, OUTPUT_KEY, output.script, wallet)? {
        Some(key) if limit.allows(key.path) => Destination::Change(key.path),
        Some(key) => Destination::OwnAddress(key.path, address(output.script)?),
        None if is_data(output.script) => Destination::Data(&output.script[1..]),
        None => Destination::Address(address(output.script)?),
    };
    Ok(Shown {
        amount: output.amount,
        destination,
    })
}

pub(crate) fn is_data(script: &[u8]) -> bool {
    !script.is_empty() && script[0] == OP_RETURN
}

/// How many confirmations its coin needs before an input with this sequence number is valid (BIP-68). Zero is no
/// delay. The network asks for it only from version 2 on, and the signer in every version.
fn delay(sequence: u32) -> Result<u32, Refusal> {
    let length = sequence % 65536;
    if sequence >= 0x8000_0000 || length == 0 {
        return Ok(0);
    }
    // A delay in time, in units of 512 seconds.
    if sequence & 0x0040_0000 != 0 {
        return Err(Refusal::RelativeLock);
    }
    Ok(length)
}

/// The lock height and the longest delay of the inputs, in blocks. Zero means that there is nothing to show. A final
/// sequence on every input disables nLockTime.
pub(crate) fn check_locks(transaction: UnsignedTransaction<'_>) -> Result<(u32, u32), Refusal> {
    let mut active = false;
    let mut longest = 0;
    for i in 0..transaction.input_count() {
        let sequence = transaction.input(i)?.sequence;
        let blocks = delay(sequence)?;
        if blocks > longest {
            longest = blocks;
        }
        if sequence != 0xffff_ffff {
            active = true;
        }
    }
    if !active {
        return Ok((0, longest));
    }
    let lock = transaction.lock_time();
    if lock >= 500_000_000 {
        return Err(Refusal::TimeLock);
    }
    Ok((lock, longest))
}

/// Refuses if two inputs spend the same output.
/// Keep the earlier inputs while checking for a double spend. Repeatedly
/// finding them from the first map would take cubic time in version 2.
#[inline(never)]
#[allow(clippy::needless_range_loop)] // The translation needs an explicit index.
pub(crate) fn refuse_duplicates(transaction: UnsignedTransaction<'_>) -> Result<(), Refusal> {
    let mut seen = [Input {
        txid: [0; 32],
        vout: 0,
        sequence: 0,
    }; crate::MAX_INPUTS];
    for i in 0..transaction.input_count() {
        let input = transaction.input(i)?;
        if spent_before(&seen, i, input) {
            return Err(Refusal::DuplicateInput);
        }
        seen[i] = input;
    }
    Ok(())
}

/// Whether an input before position `i` spends the same output as `input`.
#[allow(clippy::needless_range_loop)] // The translation cannot iterate over borrowed arrays.
fn spent_before(seen: &[Input; crate::MAX_INPUTS], i: usize, input: Input) -> bool {
    for j in 0..i {
        if same_output(&seen[j], &input) {
            return true;
        }
    }
    false
}

fn same_output(one: &Input, other: &Input) -> bool {
    one.txid == other.txid && one.vout == other.vout
}

/// Checks every input, and adds up what they spend. Their paths say what may be change.
fn total_spent(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
) -> Result<(u64, ChangeLimit, SpentHashes), Refusal> {
    let mut total = 0;
    let mut limit = ChangeLimit::new();
    let mut writer = SpentWriter::new();
    for i in 0..file.transaction().input_count() {
        let spent = spent(file, wallet, i)?;
        total = money::add(total, spent.amount)?;
        limit = limit.with_input(spent.key.path);
        writer.add(spent.amount, &spent.key);
    }
    Ok((total, limit, writer.finish()))
}

/// What the outputs come to. What is in `all` and in neither `to_others` nor `to_ourselves` is change.
pub(crate) struct Totals {
    pub(crate) all: u64,
    pub(crate) to_others: u64,
    pub(crate) to_ourselves: u64,
    /// The part of `to_others` that goes to addresses, and not to data.
    pub(crate) payments: u64,
    /// Whether an output pays an address of others. One of zero counts.
    pub(crate) has_payment: bool,
    /// Whether an output pays an address of our own that is not change.
    pub(crate) has_own: bool,
}

/// Checks every output, and adds them up. What the pages tell about all of them together is found here once, for
/// each look at an output goes through the maps of the file from their start.
fn total_outputs(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    limit: ChangeLimit,
) -> Result<Totals, Refusal> {
    let mut all = 0;
    let mut to_others = 0;
    let mut to_ourselves = 0;
    let mut payments = 0;
    let mut has_payment = false;
    let mut has_own = false;
    for i in 0..file.transaction().output_count() {
        let output = shown(file, wallet, limit, i)?;
        all = money::add(all, output.amount)?;
        match output.destination {
            Destination::Change(_) => {}
            Destination::OwnAddress(_, _) => {
                to_ourselves += output.amount;
                has_own = true;
            }
            Destination::Address(_) => {
                to_others += output.amount;
                payments += output.amount;
                has_payment = true;
            }
            Destination::Data(_) => to_others += output.amount,
        }
    }
    Ok(Totals {
        all,
        to_others,
        to_ourselves,
        payments,
        has_payment,
        has_own,
    })
}
