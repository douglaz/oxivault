//! Reviews and partial signatures for an approved native SegWit shared wallet.

#![allow(clippy::needless_range_loop)] // The translation does not model enumerate.

use crate::change::ChangeLimit;
use crate::derive::PrivateKey;
use crate::descriptor::{ExtendedPublicKey, MAX_SIGNERS};
use crate::digest::{witness_digest, SIGHASH_ALL};
use crate::keys::{find_claim, Wallet, INPUT_KEY, OUTPUT_KEY};
use crate::pages::{fixed, page_of, row, row_count, summary_topic, title, Topic, LAST_TOPICS};
use crate::psbt::{check_signature_room, find};
use crate::review::{
    check_locks, check_sighash_type, funding, is_data, refuse_duplicates, Facts, Totals,
};
use crate::shared_script::sorted_children;
use crate::signed::{put, signature_key, write_field};
use crate::texts::{piece, piece_count, push_all, push_number};
use crate::wire::Reader;
use crate::{
    address, money, Curve, Destination, Key, KeyPath, Output, Page, Psbt, Refusal, SharedWallet,
    Shown, Signature, Text, ToSign, WalletKey, ROWS,
};

const IN_WITNESS_SCRIPT: u64 = 0x05;
const OUT_WITNESS_SCRIPT: u64 = 0x01;
const PATH_ROW: usize = 20;

/// Review data for a single PSBT and its approved wallet. It contains public keys only.
pub struct SharedReview<'a> {
    facts: Facts<'a>,
    account: u32,
    required: u8,
    signers: usize,
}

impl<'a> SharedReview<'a> {
    /// Check and show this payment using the approved list. One slot per input and output is enough.
    #[inline(never)]
    pub fn new<C: Curve>(
        curve: &C,
        wallet: &'a SharedWallet<'a>,
        file: Psbt<'a>,
        space: &'a mut [WalletKey],
    ) -> Result<Self, Refusal> {
        let tx = file.transaction();
        let inputs = tx.input_count();
        let outputs = tx.output_count();
        if outputs == 0 {
            return Err(Refusal::NoOutputs);
        }
        if space.len() < inputs + outputs {
            return Err(Refusal::KeySpaceTooSmall);
        }
        refuse_duplicates(tx)?;
        let (lock_height, delay) = check_locks(tx)?;
        let (required, signers) = wallet.threshold();
        let branches = Branches {
            // An invalid child on an unused branch does not invalidate this payment.
            keys: [wallet.branch(curve, false), wallet.branch(curve, true)],
            fingerprint: wallet.fingerprint(),
            account: wallet.account(),
            own: wallet.own,
            required,
            count: signers,
        };
        let (total_in, limit) = review_inputs(curve, file, &branches, &mut space[..inputs])?;
        let totals = review_outputs(
            curve,
            file,
            &branches,
            limit,
            &mut space[inputs..inputs + outputs],
        )?;
        if totals.all > total_in {
            return Err(Refusal::OutputsExceedInputs);
        }
        Ok(Self {
            facts: Facts {
                file,
                wallet: Wallet {
                    master: wallet.master,
                    fingerprint: wallet.fingerprint(),
                    keys: &space[..inputs + outputs],
                },
                limit,
                fee: total_in - totals.all,
                to_others: totals.to_others,
                to_ourselves: totals.to_ourselves,
                payments: totals.payments,
                has_payment: totals.has_payment,
                has_own: totals.has_own,
                lock_height,
                delay,
            },
            account: wallet.account(),
            required,
            signers,
        })
    }

    pub fn output(&self, i: usize) -> Result<Shown<'a>, Refusal> {
        shown_at(self.facts, i)
    }

    pub fn fee(&self) -> u64 {
        self.facts.fee
    }
}

fn shown_at<'a>(facts: Facts<'a>, i: usize) -> Result<Shown<'a>, Refusal> {
    let tx = facts.file.transaction();
    let output = tx.output(i)?;
    let key = facts.wallet.keys[tx.input_count() + i];
    let owned = if key.tap_script[1] == 32 {
        Some(key)
    } else {
        None
    };
    shown(output, owned, facts.limit)
}

fn payment_topic(facts: Facts<'_>, i: usize) -> Result<Topic<'_>, Refusal> {
    let count = facts.file.transaction().output_count();
    if i < count {
        return Ok(Topic::Output {
            number: i + 1,
            count,
            shown: shown_at(facts, i)?,
        });
    }
    summary_topic(facts, i - count)
}

struct Branches {
    keys: [Result<[ExtendedPublicKey; MAX_SIGNERS], Refusal>; 2],
    fingerprint: [u8; 4],
    account: u32,
    own: usize,
    required: u8,
    count: usize,
}

fn review_inputs<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    branches: &Branches,
    space: &mut [WalletKey],
) -> Result<(u64, ChangeLimit), Refusal> {
    let mut total_in = 0;
    let mut limit = ChangeLimit::new();
    for i in 0..space.len() {
        let (key, amount) = checked_input(curve, file, branches, i)?;
        limit = limit.with_input(key.path);
        total_in = money::add(total_in, amount)?;
        space[i] = key;
    }
    Ok((total_in, limit))
}

fn checked_input<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    branches: &Branches,
    i: usize,
) -> Result<(WalletKey, u64), Refusal> {
    let map = file.input_map(i)?;
    check_signature_room(map)?;
    let spent = shared_funding(file, i)?;
    check_sighash_type(find(map, 0x03)?, SIGHASH_ALL)?;
    let Some(key) = checked_key(curve, branches, map, INPUT_KEY, spent.script)? else {
        return Err(Refusal::InputNotOurs);
    };
    Ok((key, spent.amount))
}

fn review_outputs<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    branches: &Branches,
    limit: ChangeLimit,
    space: &mut [WalletKey],
) -> Result<Totals, Refusal> {
    let mut total_out = 0;
    let mut to_others = 0;
    let mut to_ourselves = 0;
    let mut payments = 0;
    let mut has_payment = false;
    let mut has_own = false;
    for i in 0..space.len() {
        let (key, amount, pays) = checked_output(curve, file, branches, limit, i)?;
        space[i] = key;
        total_out = money::add(total_out, amount)?;
        match pays {
            Pays::Change => {}
            Pays::Ours => {
                to_ourselves += amount;
                has_own = true;
            }
            Pays::Others => {
                to_others += amount;
                payments += amount;
                has_payment = true;
            }
            Pays::Data => to_others += amount,
        }
    }
    Ok(Totals {
        all: total_out,
        to_others,
        to_ourselves,
        payments,
        has_payment,
        has_own,
    })
}

enum Pays {
    Change,
    Ours,
    Others,
    Data,
}

fn checked_output<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    branches: &Branches,
    limit: ChangeLimit,
    i: usize,
) -> Result<(WalletKey, u64, Pays), Refusal> {
    let out = file.transaction().output(i)?;
    let key = checked_key(curve, branches, file.output_map(i)?, OUTPUT_KEY, out.script)?;
    let (key, pays) = match key {
        Some(key) => {
            let pays = if limit.allows(key.path) {
                Pays::Change
            } else {
                Pays::Ours
            };
            (key, pays)
        }
        None if is_data(out.script) => (WalletKey::EMPTY, Pays::Data),
        None => {
            address(out.script)?;
            (WalletKey::EMPTY, Pays::Others)
        }
    };
    Ok((key, out.amount, pays))
}

fn shared_funding(file: Psbt<'_>, i: usize) -> Result<Output<'_>, Refusal> {
    let map = file.input_map(i)?;
    if find(map, 0x00)?.is_none() {
        return Err(Refusal::NoPreviousTransaction);
    }
    funding(map, file.transaction().input(i)?)
}

fn checked_key<C: Curve>(
    curve: &C,
    branches: &Branches,
    map: &[u8],
    kind: u64,
    program: &[u8],
) -> Result<Option<WalletKey>, Refusal> {
    let Some(claim) = find_claim(map, kind, branches.fingerprint)? else {
        return Ok(None);
    };
    if claim.taproot {
        return Err(Refusal::UnexpectedPath);
    }
    let path = shared_path(claim.origin, branches.account)?;
    let branch = branches.keys[path.change as usize]?;
    let script = sorted_children(
        curve,
        &branch[..branches.count],
        branches.own,
        branches.required,
        path.index,
    )?;
    if script.own_key.as_slice() != claim.data {
        return Err(Refusal::KeyMismatch);
    }
    let expected = script.program();
    if expected.as_slice() != program {
        return Err(Refusal::ScriptMismatch);
    }
    let input = kind == INPUT_KEY;
    match find(
        map,
        if input {
            IN_WITNESS_SCRIPT
        } else {
            OUT_WITNESS_SCRIPT
        },
    )? {
        Some(value) if value != script.bytes() => return Err(Refusal::ScriptMismatch),
        None if input => return Err(Refusal::WitnessScriptMissing),
        _ => {}
    }
    Ok(Some(WalletKey {
        path,
        public_key: script.own_key,
        tap_script: expected,
    }))
}

fn shared_path(origin: &[u8], account: u32) -> Result<KeyPath, Refusal> {
    use crate::derive::HARDENED;
    let mut r = Reader::new(origin);
    r.take(4)?;
    if r.u32()? != HARDENED + 48
        || r.u32()? != HARDENED + 1
        || r.u32()? != HARDENED + account
        || r.u32()? != HARDENED + 2
    {
        return Err(Refusal::UnexpectedPath);
    }
    let branch = r.u32()?;
    let index = r.u32()?;
    r.finish()?;
    if branch > 1 || index >= HARDENED {
        return Err(Refusal::UnexpectedPath);
    }
    Ok(KeyPath {
        account,
        change: branch == 1,
        index,
        taproot: false,
    })
}

fn shown(
    out: Output<'_>,
    key: Option<WalletKey>,
    limit: ChangeLimit,
) -> Result<Shown<'_>, Refusal> {
    let destination = match key {
        Some(key) if limit.allows(key.path) => Destination::Change(key.path),
        Some(key) => Destination::OwnAddress(key.path, address(out.script)?),
        None if is_data(out.script) => Destination::Data(&out.script[1..]),
        None => Destination::Address(address(out.script)?),
    };
    Ok(Shown {
        amount: out.amount,
        destination,
    })
}

/// The reader cannot reach approval before the last page.
pub struct SharedPaymentSession<'a> {
    review: SharedReview<'a>,
    position: usize,
    count: usize,
}

pub enum SharedPaymentAnswer<'a> {
    Reading(SharedPaymentSession<'a>),
    Approved(SharedSigningRequest<'a>),
    Cancelled,
}

impl<'a> SharedPaymentSession<'a> {
    pub fn new(review: SharedReview<'a>) -> Result<Self, Refusal> {
        let count = shared_pages(review.facts)?;
        Ok(Self {
            review,
            position: 0,
            count,
        })
    }

    pub fn page_count(&self) -> usize {
        self.count
    }

    pub fn position(&self) -> usize {
        self.position
    }

    pub fn page(&self) -> Result<Page, Refusal> {
        if self.position == 0 {
            let mut threshold = Text::new();
            push_number(&mut threshold, self.review.required as u64);
            push_all(&mut threshold, b" of ");
            push_number(&mut threshold, self.review.signers as u64);
            return Ok(Page {
                title: fixed(b"Shared wallet"),
                rows: [
                    threshold,
                    fixed(b"This device adds"),
                    fixed(b"one signature."),
                    fixed(b"Other signatures"),
                    fixed(b"are not checked."),
                    Text::new(),
                ],
            });
        }
        shared_page(self.review.facts, self.position - 1)
    }

    pub fn press(self, key: Key) -> SharedPaymentAnswer<'a> {
        match key {
            Key::Next if self.position + 1 < self.count => SharedPaymentAnswer::Reading(Self {
                position: self.position + 1,
                ..self
            }),
            Key::Back if self.position > 0 => SharedPaymentAnswer::Reading(Self {
                position: self.position - 1,
                ..self
            }),
            Key::Approve if self.position + 1 == self.count => {
                SharedPaymentAnswer::Approved(SharedSigningRequest {
                    review: self.review,
                })
            }
            Key::Cancel => SharedPaymentAnswer::Cancelled,
            _ => SharedPaymentAnswer::Reading(self),
        }
    }
}

fn shared_pages(facts: Facts<'_>) -> Result<usize, Refusal> {
    let mut count = 1;
    for i in 0..facts.file.transaction().output_count() + LAST_TOPICS {
        count += topic_pages(payment_topic(facts, i)?);
    }
    Ok(count)
}

fn shared_page(facts: Facts<'_>, mut n: usize) -> Result<Page, Refusal> {
    for i in 0..facts.file.transaction().output_count() + LAST_TOPICS {
        let topic = payment_topic(facts, i)?;
        let count = topic_pages(topic);
        if n < count {
            return Ok(show_topic(topic, n));
        }
        n -= count;
    }
    Err(Refusal::OutOfRange)
}

// For our outputs, finish the existing rows with the BIP-48 path.
fn path_at(topic: Topic<'_>) -> Option<(usize, Text)> {
    if let Topic::Output { shown, .. } = topic {
        let (start, path) = match shown.destination {
            Destination::Change(path) => (2, path),
            Destination::OwnAddress(path, to) => (1 + crate::pages::address_rows(to), path),
            _ => return None,
        };
        let mut text = fixed(b"m/48h/1h/");
        push_number(&mut text, path.account as u64);
        push_all(&mut text, if path.change { b"h/2h/1/" } else { b"h/2h/0/" });
        push_number(&mut text, path.index as u64);
        return Some((start, text));
    }
    None
}

fn topic_pages(topic: Topic<'_>) -> usize {
    let rows = match path_at(topic) {
        Some((start, path)) => start + piece_count(path.as_bytes().len(), PATH_ROW),
        None => row_count(topic),
    };
    piece_count(rows, ROWS)
}

fn show_topic(topic: Topic<'_>, n: usize) -> Page {
    let Some((start, path)) = path_at(topic) else {
        return page_of(topic, n);
    };
    let end = start + piece_count(path.as_bytes().len(), PATH_ROW);
    let mut rows = [Text::new(); ROWS];
    let mut i = 0;
    while i < ROWS {
        let at = n * ROWS + i;
        if at < start {
            rows[i] = row(topic, at);
        } else if at < end {
            rows[i] = piece(path.as_bytes(), PATH_ROW, at - start);
        }
        i += 1;
    }
    Page {
        title: title(topic),
        rows,
    }
}

/// Permission to sign a reviewed shared payment.
pub struct SharedSigningRequest<'a> {
    review: SharedReview<'a>,
}

impl SharedSigningRequest<'_> {
    pub fn input_count(&self) -> usize {
        self.review.facts.file.transaction().input_count()
    }

    pub fn to_sign(&self, i: usize) -> Result<ToSign, Refusal> {
        shared_to_sign(self.review.facts.file, self.review.facts.wallet.keys, i)
    }

    /// Verify each signature before writing any of them.
    #[inline(never)]
    pub fn sign<C: Curve>(
        &self,
        curve: &C,
        space: &mut [Signature],
        out: &mut [u8],
    ) -> Result<usize, Refusal> {
        let count = self.input_count();
        if space.len() < count {
            return Err(Refusal::SignatureSpaceTooSmall);
        }
        let facts = self.review.facts;
        let account = facts
            .wallet
            .master
            .shared_account(curve, self.review.account)?;
        let branches = [account.child(curve, 0), account.child(curve, 1)];
        make_signatures(
            curve,
            facts.file,
            facts.wallet.keys,
            &branches,
            &mut space[..count],
        )?;
        write_shared(facts.file, facts.wallet.keys, &space[..count], out)
    }
}

fn shared_to_sign(file: Psbt<'_>, keys: &[WalletKey], i: usize) -> Result<ToSign, Refusal> {
    let spent = shared_funding(file, i)?;
    let map = file.input_map(i)?;
    let Some(script) = find(map, IN_WITNESS_SCRIPT)? else {
        return Err(Refusal::WitnessScriptMissing);
    };
    let key = keys[i];
    let digest = witness_digest(file.transaction(), i, script, spent.amount)?;
    Ok(ToSign { key, digest })
}

fn write_shared(
    file: Psbt<'_>,
    keys: &[WalletKey],
    space: &[Signature],
    out: &mut [u8],
) -> Result<usize, Refusal> {
    let at = put(out, 0, file.head)?;
    let at = write_shared_inputs(file, keys, space, out, at)?;
    put(out, at, file.outputs)
}

fn write_shared_inputs(
    file: Psbt<'_>,
    keys: &[WalletKey],
    space: &[Signature],
    out: &mut [u8],
    mut at: usize,
) -> Result<usize, Refusal> {
    for i in 0..space.len() {
        at = write_shared_input(file.input_map(i)?, keys[i], &space[i], out, at)?;
    }
    Ok(at)
}

fn write_shared_input(
    map: &[u8],
    key: WalletKey,
    signature: &Signature,
    out: &mut [u8],
    at: usize,
) -> Result<usize, Refusal> {
    let field = signature_key(&key.public_key);
    let encoded = &signature.encoded[..signature.length];
    write_field(map, &field, encoded, &[SIGHASH_ALL as u8], out, at)
}

fn make_signatures<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    keys: &[WalletKey],
    branches: &[Result<PrivateKey, Refusal>; 2],
    space: &mut [Signature],
) -> Result<(), Refusal> {
    for i in 0..space.len() {
        let to_sign = shared_to_sign(file, keys, i)?;
        space[i] = sign_one(curve, branches, to_sign)?;
    }
    Ok(())
}

fn sign_one<C: Curve>(
    curve: &C,
    branches: &[Result<PrivateKey, Refusal>; 2],
    to_sign: ToSign,
) -> Result<Signature, Refusal> {
    let ToSign { key, digest } = to_sign;
    let private = branches[key.path.change as usize]?.child(curve, key.path.index)?;
    if private.public_key(curve)? != key.public_key {
        return Err(Refusal::KeyMismatch);
    }
    let raw = private.sign(curve, &digest)?;
    if !curve.verify(&key.public_key, &digest, &raw) {
        return Err(Refusal::BadSignature);
    }
    Ok(crate::signing::encode(&raw))
}
