//! A payment file on its whole way: read, shown, signed and written.
//!
//! [`build`] makes a file from the bytes of the fuzzer, first an honest one and then changes to it. [`judge`]
//! reads the file with the `bitcoin` crate and says what the signer must show and sign, or that it must refuse.
//!
//! All of this is for a payment from a shared wallet as well, if there is a [`List`].

#[path = "../../compare/tests/common/v2.rs"]
mod v2;
use crate::input::Input;
use crate::shared::List;
use crate::wallet::{path, Key, Wallet, PASSPHRASE, WALLET, WORDS};
use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::Hash;
use bitcoin::secp256k1::{ecdsa, schnorr, Message, PublicKey};
use bitcoin::sighash::{EcdsaSighashType, Prevouts, SighashCache, TapSighashType};
use bitcoin::{
    absolute, relative, transaction, Address, Amount, Denomination, Network, OutPoint, Psbt,
};
use bitcoin::{ScriptBuf, Sequence, Transaction, TxIn, TxOut, VarInt, Witness, XOnlyPublicKey};
use oxivault_signer_core as core;
use oxivault_signer_core::{
    Answer, KeyPath, Refusal, SharedPaymentAnswer, SharedPaymentSession, SharedReview,
    SharedWallet, WalletKey,
};
use std::collections::BTreeSet;

/// Keys and values, in order.
pub type Map = Vec<(Vec<u8>, Vec<u8>)>;

// ---- The maps of a file ----

fn piece(rest: &mut &[u8]) -> Option<Vec<u8>> {
    let (VarInt(length), used) = bitcoin::consensus::deserialize_partial(rest).ok()?;
    let end = used.checked_add(usize::try_from(length).ok()?)?;
    let piece = rest.get(used..end)?.to_vec();
    *rest = &rest[end..];
    Some(piece)
}

pub fn split(file: &[u8]) -> Option<Vec<Map>> {
    let mut rest = file.strip_prefix(b"psbt\xff")?;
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
    let mut file = b"psbt\xff".to_vec();
    for map in maps {
        for (key, value) in map {
            file.extend(serialize(key));
            file.extend(serialize(value));
        }
        file.push(0);
    }
    file
}

// ---- Building ----

/// The bytes of data that a page of a review shows.
const DATA_ON_A_PAGE: usize = 48;

fn a_path(input: &mut Input) -> KeyPath {
    let choice = input.byte();
    let index = [0, 1, 100_000, 99_999, 100, 101, 102, 0x7fff_ffff][choice as usize >> 5];
    KeyPath {
        taproot: choice & 1 != 0,
        change: choice & 2 != 0,
        account: [0, 0, 0, 0, 0, 1, 2, 0x7fff_ffff][(choice >> 2) as usize & 7],
        index,
    }
}

fn an_amount(input: &mut Input) -> u64 {
    match input.byte() {
        0 => 0,
        1 => core::MAX_MONEY,
        2 => core::MAX_MONEY + 1,
        3 => u64::MAX,
        4 => (input.word() as u64) << 32 | input.word() as u64,
        5..=99 => input.half() as u64,
        _ => input.word() as u64,
    }
}

fn a_script(input: &mut Input) -> ScriptBuf {
    let choice = input.below(12);
    let filled = |start: &[u8], count: usize, end: &[u8], input: &mut Input| {
        let middle = match input.byte() {
            0 => vec![0; count],
            1 => vec![0xff; count],
            _ => (0..count).map(|_| input.byte()).collect(),
        };
        ScriptBuf::from_bytes([start, &middle, end].concat())
    };
    match choice {
        0..=2 => filled(&[0, 20], 20, &[], input),
        3 => filled(&[0, 32], 32, &[], input),
        4 | 5 => filled(&[0x51, 32], 32, &[], input),
        6 => filled(&[0x76, 0xa9, 20], 20, &[0x88, 0xac], input),
        7 => filled(&[0xa9, 20], 20, &[0x87], input),
        8 => {
            let (version, length) = (0x51 + input.below(16) as u8, 2 + input.below(39));
            filled(&[version, length as u8], length, &[], input)
        }
        9 | 10 => {
            let length = [input.below(40), input.half() as usize % 3000][choice - 9];
            filled(&[0x6a], length, &[], input)
        }
        _ => {
            let length = input.below(45);
            ScriptBuf::from_bytes(input.bytes(length).to_vec())
        }
    }
}

pub fn an_output(value: u64, script_pubkey: ScriptBuf) -> TxOut {
    TxOut {
        value: Amount::from_sat(value),
        script_pubkey,
    }
}

/// Mostly a block height, and sometimes at the border to a time or beyond.
fn a_lock_time(word: u32) -> u32 {
    match word % 8 {
        0 => word,
        1 => 499_999_999,
        2 => 500_000_000,
        _ => word % 500_000_000,
    }
}

/// Mostly without a delay after the coin, and sometimes with one, or almost.
fn a_sequence(word: u32) -> u32 {
    match word % 8 {
        0 => word,
        1 => word >> 8 & 0x40_0001,
        2 => word & 0x7fff_0000,
        3 | 4 => u32::MAX,
        _ => word | 1 << 31,
    }
}

fn a_transaction(input: &mut Input, coins: Vec<OutPoint>, output: Vec<TxOut>) -> Transaction {
    let plain = input.flag();
    let mut other = |usual: u32, unusual: fn(u32) -> u32| match plain {
        true => usual,
        false => unusual(input.word()),
    };
    Transaction {
        version: transaction::Version(other(2, |word| word) as i32),
        lock_time: absolute::LockTime::from_consensus(other(0, a_lock_time)),
        input: coins
            .into_iter()
            .map(|previous_output| TxIn {
                previous_output,
                script_sig: ScriptBuf::new(),
                sequence: Sequence(other(0xffff_fffd, a_sequence)),
                witness: Witness::new(),
            })
            .collect(),
        output,
    }
}

/// The maps of a file that an honest computer could make, and whether the signer has to take it. The last output has
/// data for so many pages, if any.
fn honest(input: &mut Input, data_pages: usize, list: Option<&List>) -> (Vec<Map>, bool) {
    let key_at = |path| list.map_or_else(|| WALLET.key(path), |list| list.key(path));
    let claim = |input, key: &Key| match list {
        Some(list) if key.witness.is_some() => list.claim(input, key),
        _ => WALLET.claim(input, key),
    };
    let shape = input.byte();
    let many = |choice: u8, rare: usize| match choice {
        15 => rare,
        few => 1 + few as usize % 4,
    };
    let (ins, outs) = (
        many(shape & 15, 63 + shape as usize % 3),
        many(shape >> 4, 65 - shape as usize % 3),
    );
    let outs = if shape == 0xf0 { 0 } else { outs };
    let mut good = ins <= 64 && (1..=64).contains(&outs);
    let (mut coins, mut ins_maps, mut total) = (vec![], Vec::<Map>::new(), 0u64);
    // Two choices in one byte, so that the inputs from before version 2 keep their meaning.
    let choice = input.byte();
    let (same, v2) = (choice & 1 != 0, choice & 2 != 0);
    let mut last = a_path(input);
    let (mut all_whole, mut all_taproot) = (true, true);
    for i in 0..ins {
        if !same && i < 8 {
            last = a_path(input);
        }
        let path = KeyPath {
            index: last.index.wrapping_add(i as u32) >> 1,
            ..last
        };
        let how = input.byte();
        if how == 0xfe && i > 0 {
            // The same coin twice.
            coins.push(coins[0]);
            ins_maps.push(ins_maps[0].clone());
            good = false;
            continue;
        }
        let foreign = list.filter(|_| how & 0x38 == 0x38);
        let key = match foreign {
            // It says that it is ours, and belongs to another list or to our words alone.
            Some(_) if how & 1 != 0 => WALLET.key(path),
            Some(list) if how & 2 != 0 => list.with_a_stranger().key(path),
            // With the script of our list beside it.
            Some(list) => Key {
                script: list.with_a_stranger().key(path).script,
                ..list.key(path)
            },
            None => key_at(path),
        };
        good &= foreign.is_none();
        // The simplest choice is a coin that may be spent, or no short input would get past the review. A coin of
        // zero, which the signer must refuse, takes the place of a coin of one.
        let amount = match i {
            0..8 => match an_amount(input) {
                0 => 1,
                1 => 0,
                amount => amount,
            },
            _ => 1000,
        };
        good &= amount > 0;
        let coin = an_output(amount, key.script.clone());
        let vout = how as usize & 3;
        let mut paid: Vec<TxOut> = (0..vout + (how as usize >> 2 & 1))
            .map(|n| an_output(n as u64, ScriptBuf::from_bytes(vec![0x51; n * 100])))
            .collect();
        paid.insert(vout.min(paid.len()), coin.clone());
        let mut source = [i as u8 + 1; 32];
        source[0] = how;
        let source = OutPoint {
            txid: bitcoin::Txid::from_byte_array(source),
            vout: 7,
        };
        let mut previous = a_transaction(input, vec![source; 1 + (how >> 7) as usize], paid);
        if how & 0x40 != 0 {
            previous.input[0].witness = Witness::from_slice(&[&[7u8; 72][..], &[2; 33], &[]]);
            previous.input[0].script_sig = ScriptBuf::from_bytes(vec![0; 23]);
        }
        coins.push(OutPoint {
            txid: previous.compute_txid(),
            vout: vout as u32,
        });
        let (whole, short) = (how >> 3 & 3 != 3 || foreign.is_some(), how >> 3 & 3 != 0);
        let mut map: Map = vec![];
        if whole {
            map.push((vec![0], serialize(&previous)));
        }
        if short {
            map.push((vec![1], serialize(&coin)));
        }
        if how & 0x20 != 0 {
            let all = [if key.path.taproot { 0 } else { 1 }, 0, 0, 0];
            map.push((vec![3], all.to_vec()));
        }
        map.extend(claim(true, &key));
        if list.is_some() && how & 0x40 != 0 {
            // Another signer was there before. Nobody checks what that one has signed.
            let (name, _) = &map[map.len() - 2];
            map.push(([&[2], &name[1..]].concat(), vec![how; 71]));
        }
        ins_maps.push(map);
        all_whole &= whole;
        all_taproot &= key.path.taproot;
        total = total.saturating_add(amount);
    }
    good &= (all_whole || all_taproot) && total <= core::MAX_MONEY;
    let (mut paid, mut out_maps, mut rest) = (vec![], vec![], total);
    for i in 0..outs {
        let how = if i < 8 { input.byte() } else { 1 };
        let mut map = vec![];
        let script = if how & 3 == 0 {
            let near = KeyPath {
                index: a_path(input).index,
                change: true,
                ..last
            };
            let path = if how & 4 != 0 { a_path(input) } else { near };
            let mut key = key_at(path);
            match (list, how & 0x18) {
                (_, 0) => {}
                (Some(list), 0x18) => {
                    // It says that it is ours, and a signer of another list can spend it.
                    key = list.with_a_stranger().key(path);
                    map = claim(false, &key);
                    map.pop();
                    good = false;
                }
                _ => map = claim(false, &key),
            }
            key.script
        } else if i < 8 {
            a_script(input)
        } else {
            ScriptBuf::from_bytes([&[0, 20], &[i as u8; 20][..]].concat())
        };
        let shown =
            script.is_op_return() || Address::from_script(&script, Network::Testnet).is_ok();
        good &= shown;
        let amount = match how >> 5 {
            0 => an_amount(input),
            1 => rest,
            // At the border of the warning about the fee.
            2 => (rest as u128 * 20 / 21) as u64 + input.below(3) as u64,
            part => (rest as u128 * part as u128 / 8) as u64,
        };
        good &= amount <= rest;
        rest = rest.saturating_sub(amount);
        paid.push(an_output(amount, script));
        out_maps.push(map);
    }
    if data_pages > 0 {
        // Each page has its own number.
        let data = (0..data_pages).flat_map(|page| [page as u8; DATA_ON_A_PAGE]);
        let script = [0x6a].into_iter().chain(data).collect();
        paid.push(an_output(0, ScriptBuf::from_bytes(script)));
        out_maps.push(vec![]);
        good &= paid.len() <= 64;
    }
    let unsigned = a_transaction(input, coins, paid);
    good &= locks(&unsigned).is_some();
    // Not how the crate writes a file, but how it writes this transaction: without a mark for witness data.
    let global = vec![(vec![0], serialize(&unsigned))];
    let mut maps = [vec![global], ins_maps, out_maps].concat();
    if v2 {
        v2::encode(&unsigned, &mut maps);
    }
    (maps, good)
}

/// Changes to the maps, and then to the bytes.
fn change(input: &mut Input, maps: &mut Vec<Map>) {
    let from = input.below(maps.len());
    let field = |input: &mut Input, map: &Map| (!map.is_empty()).then(|| input.below(map.len()));
    let what = input.below(12);
    let at = field(input, &maps[from]);
    match (what, at) {
        (0 | 1, Some(at)) => {
            // In the key or the value.
            let (key, value) = &mut maps[from][at];
            let bytes = if what == 0 { value } else { key };
            if !bytes.is_empty() {
                let place = input.below(bytes.len());
                bytes[place] ^= 1 << input.below(8);
            }
        }
        (2, Some(at)) => drop(maps[from].remove(at)),
        (3, Some(at)) => {
            let to = input.below(maps.len());
            let copy = maps[from][at].clone();
            maps[to].push(copy);
        }
        (4, _) => {
            let to = input.below(maps.len());
            maps.swap(from, to);
        }
        (5 | 6, _) => {
            let kind = [
                0, 1, 2, 3, 5, 6, 7, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0xfb, 0xfc, 0xfd,
            ][input.below(16)];
            let (more, length) = (input.below(36), input.below(40));
            let key = [&[kind], input.bytes(more)].concat();
            let value = match what {
                5 => input.bytes(length).to_vec(),
                // It looks as if it were about the wallet.
                _ => [&[0][..], &WALLET.fingerprint, input.bytes(length)].concat(),
            };
            let at = input.below(maps[from].len() + 1);
            maps[from].insert(at, (key, value));
        }
        (7, Some(at)) => {
            // Another number in a path, or another length.
            let value = &mut maps[from][at].1;
            let length = input.below(value.len() + 3);
            value.resize(length, input.byte());
        }
        (8, Some(at)) => {
            let value = &mut maps[from][at].1;
            let place = input.below(value.len() + 1) & !3;
            let new = [0, 1, 1 << 31, 84 + (1 << 31), 86 + (1 << 31), u32::MAX][input.below(6)];
            let end = (place + 4).min(value.len());
            value[place..end].copy_from_slice(&u32::to_le_bytes(new)[..end - place]);
        }
        (9, _) => {
            // Up to as many as the largest file can have. The fuzzer notices if one takes long.
            let most = if input.below(4) == 0 { 32_000 } else { 50 };
            let count = input.below(most) as u16;
            let key = |i: u16| [&[0x40][..], &i.to_be_bytes()].concat();
            maps[from].extend((0..count).map(|i| (key(i), vec![])));
        }
        (10, _) => drop(maps.remove(from)),
        // What a file says about itself, and what kind of signature it asks for.
        (11, _) if input.flag() => {
            let (kind, value) = (if from == 0 { 0xfb } else { 3 }, input.below(4) as u32);
            maps[from].push((vec![kind], value.to_le_bytes().to_vec()));
        }
        _ => maps.insert(from, vec![]),
    }
    if maps.is_empty() {
        maps.push(vec![]);
    }
}

fn change_bytes(input: &mut Input, file: &mut Vec<u8>) {
    if file.is_empty() {
        return;
    }
    let at = input.half() as usize % file.len();
    match input.below(6) {
        0 => file.truncate(at),
        1 => file.insert(at, input.byte()),
        2 => drop(file.remove(at)),
        3 => file[at] = [0, 1, 0xfc, 0xfd, 0xfe, 0xff][input.below(6)],
        // A length in a longer form than it needs.
        4 => drop(file.splice(at..=at, [0xfd, file[at], 0])),
        _ => file[at] = input.byte(),
    }
}

/// A file, and whether nothing in it has been changed that the signer would have to take.
pub fn build(input: &mut Input, list: Option<&List>) -> (Vec<u8>, bool) {
    build_long(input, 0, list)
}

pub fn build_long(input: &mut Input, data_pages: usize, list: Option<&List>) -> (Vec<u8>, bool) {
    let (mut maps, good) = honest(input, data_pages, list);
    let changes = [0, 1, 1, 2, 3, 0, 0, 1][input.below(8)];
    for _ in 0..changes {
        change(input, &mut maps);
    }
    let mut file = join(&maps);
    let mut byte_changes = 0;
    if input.below(4) == 1 {
        byte_changes = 1 + input.below(3);
        for _ in 0..byte_changes {
            change_bytes(input, &mut file);
        }
    }
    (file, good && changes + byte_changes == 0)
}

// ---- What the signer must say ----

pub enum To {
    Change(KeyPath),
    Own(KeyPath, String),
    Address(String),
    Data(Vec<u8>),
}

pub struct Expected {
    pub maps: Vec<Map>,
    pub tx: Transaction,
    pub spent: Vec<(TxOut, Key)>,
    pub to: Vec<To>,
    /// The payment is not valid before the block after this one. 0 is no lock.
    pub height: u32,
    /// A coin needs so many confirmations first. 0 is no delay.
    pub delay: u16,
    /// Of the shared wallet: so many signatures of so many signers.
    pub threshold: Option<(usize, usize)>,
}

/// The value of a type without key data. The outer `None` means that the file must be refused.
pub fn plain(map: &[(Vec<u8>, Vec<u8>)], kind: u8) -> Option<Option<&Vec<u8>>> {
    let mut found = map.iter().filter(|(key, _)| key[0] == kind);
    match found.next() {
        None => Some(None),
        Some((key, value)) => (key.len() == 1 && found.next().is_none()).then_some(Some(value)),
    }
}

/// The wallet's key that owns the script. The outer `None` means that the file must be refused.
fn owner(wallet: &Wallet, map: &Map, input: bool, script: &ScriptBuf) -> Option<Option<Key>> {
    let (legacy, tap, internal) = if input { (6, 0x16, 0x17) } else { (2, 7, 5) };
    let mut claims = vec![];
    for (key, value) in map {
        // Script trees are not for this signer, whoever they belong to.
        if (input && matches!(key[0], 0x14 | 0x15 | 0x18)) || (!input && key[0] == 6) {
            return None;
        }
        let origin = match key[0] {
            kind if kind == legacy => &value[..],
            kind if kind == tap => value.strip_prefix(&[0])?,
            _ => continue,
        };
        if let Some(numbers) = origin.strip_prefix(&wallet.fingerprint) {
            claims.push((key[0] == tap, &key[1..], numbers));
        }
    }
    let (taproot, name, numbers) = match claims[..] {
        [] => return Some(None),
        [one] => one,
        _ => return None,
    };
    let (numbers, []) = numbers.as_chunks() else {
        return None;
    };
    let numbers: Vec<_> = numbers.iter().map(|n| u32::from_le_bytes(*n)).collect();
    let key = wallet.key(path(&numbers, taproot)?);
    let inside = plain(map, internal)?.map(|k| &k[..]);
    let good = name == key.name() && *script == key.script && inside == taproot.then_some(name);
    good.then_some(Some(key))
}

/// What an input spends, by its map.
fn coin(map: &Map, point: OutPoint) -> Option<TxOut> {
    let short = plain(map, 1)?;
    let Some(previous) = plain(map, 0)? else {
        return deserialize(short?).ok();
    };
    let previous: Transaction = deserialize(previous).ok()?;
    if previous.input.is_empty() || previous.compute_txid() != point.txid {
        return None;
    }
    let coin = previous.output.get(point.vout as usize)?.clone();
    short
        .is_none_or(|short| *short == serialize(&coin))
        .then_some(coin)
}

/// The height and the longest delay in blocks that the user must see, or 0. Nothing if a lock is of a kind that the
/// signer must refuse, whatever the version of the transaction says about delays.
fn locks(tx: &Transaction) -> Option<(u32, u16)> {
    let mut longest = 0;
    for delay in tx
        .input
        .iter()
        .filter_map(|i| i.sequence.to_relative_lock_time())
    {
        match delay {
            relative::LockTime::Blocks(blocks) => {
                longest = longest.max(blocks.to_consensus_u32() as u16)
            }
            relative::LockTime::Time(units) if units.to_consensus_u32() as u16 == 0 => {}
            relative::LockTime::Time(_) => return None,
        }
    }
    match tx.lock_time {
        _ if !tx.is_lock_time_enabled() => Some((0, longest)),
        absolute::LockTime::Blocks(height) => Some((height.to_consensus_u32(), longest)),
        absolute::LockTime::Seconds(_) => None,
    }
}

/// The bitcoin crate reads v0. Reconstruct a v2 transaction independently
/// with the crate's consensus decoders, including the two lock-time choices.
fn transaction_v2(maps: &[Map]) -> Option<Transaction> {
    fn word(m: &Map, k: u8, default: u32) -> Option<u32> {
        match plain(m, k)? {
            Some(v) => deserialize(v).ok(),
            None => Some(default),
        }
    }
    let g = maps.first()?;
    if plain(g, 0)?.is_some() || plain(g, 6)?.is_some_and(|v| v.len() != 1 || v[0] & 3 != 0) {
        return None;
    }
    let count = |k| match plain(g, k)??.as_slice() {
        [n @ 1..=64] => Some(usize::from(*n)),
        _ => None,
    };
    let n = count(4)?;
    if maps.len() != 1 + n + count(5)? {
        return None;
    }
    let mut tx = Transaction {
        version: deserialize(plain(g, 2)??).ok()?,
        lock_time: absolute::LockTime::from_consensus(word(g, 3, 0)?),
        input: vec![],
        output: vec![],
    };
    let mut heights = vec![];
    let mut times = vec![];
    let mut required = 0;
    for m in &maps[1..=n] {
        let (height, time) = (plain(m, 18)?, plain(m, 17)?);
        required += usize::from(height.is_some() || time.is_some());
        if let Some(v) = height {
            let h = deserialize::<u32>(v).ok()?;
            heights.push(absolute::Height::from_consensus(h).ok()?.to_consensus_u32());
            if h == 0 {
                return None;
            }
        }
        if let Some(v) = time {
            let t = deserialize::<u32>(v).ok()?;
            times.push(absolute::Time::from_consensus(t).ok()?.to_consensus_u32());
        }
        tx.input.push(TxIn {
            previous_output: OutPoint {
                txid: deserialize(plain(m, 14)??).ok()?,
                vout: deserialize(plain(m, 15)??).ok()?,
            },
            sequence: Sequence(word(m, 16, u32::MAX)?),
            ..TxIn::default()
        });
    }
    if required > 0 {
        let locks = [heights, times].into_iter().find(|v| v.len() == required)?;
        tx.lock_time = absolute::LockTime::from_consensus(locks.into_iter().max()?);
    }
    for m in &maps[1 + n..] {
        tx.output.push(an_output(
            deserialize(plain(m, 3)??).ok()?,
            ScriptBuf::from_bytes(plain(m, 4)??.clone()),
        ));
    }
    Some(tx)
}

/// Nothing if the signer must refuse the file.
pub fn judge(file: &[u8], list: Option<&List>) -> Option<Expected> {
    let owner = |map: &Map, input, script: &ScriptBuf| match list {
        Some(list) => list.owner(map, input, script),
        None => owner(&WALLET, map, input, script),
    };
    let maps = split(file)?;
    for map in &maps {
        let keys: BTreeSet<_> = map.iter().map(|(key, _)| key).collect();
        // The crate reads only the first byte of a type.
        let readable = |key: &[u8]| bitcoin::consensus::deserialize_partial::<VarInt>(key).is_ok();
        if keys.len() != map.len() || map.len() > 40 || !keys.iter().all(|key| readable(key)) {
            return None;
        }
    }
    let v2 = plain(maps.first()?, 0xfb)?.is_some_and(|v| v == &2u32.to_le_bytes());
    let tx = if v2 {
        transaction_v2(&maps)?
    } else {
        // The crate gives the transaction, from a file with nothing else in it.
        let mut bare = vec![vec![]; maps.len()];
        bare[0] = maps
            .first()?
            .iter()
            .filter(|(key, _)| matches!(key[0], 0 | 0xfb))
            .cloned()
            .collect();
        Psbt::deserialize(&join(&bare)).ok()?.unsigned_tx
    };
    let within = maps.len() == 1 + tx.input.len() + tx.output.len()
        && (1..=64).contains(&tx.input.len())
        && (1..=64).contains(&tx.output.len());
    let points: BTreeSet<_> = tx.input.iter().map(|i| i.previous_output).collect();
    if !within || points.len() != tx.input.len() {
        return None;
    }
    let (height, delay) = locks(&tx)?;
    let (inputs, outputs) = maps[1..].split_at(tx.input.len());
    // bitcoin 0.32 treats BIP-370 transaction fields as unknown in version 0.
    let has = |map: &Map, kinds: std::ops::RangeInclusive<u8>| {
        map.iter().any(|(key, _)| kinds.contains(&key[0]))
    };
    if !v2
        && (has(&maps[0], 2..=6)
            || inputs.iter().any(|m| has(m, 14..=18))
            || outputs.iter().any(|m| has(m, 3..=4)))
    {
        return None;
    }
    // The amount of one input is no secret between Taproot inputs, but it is between others.
    let all = |kind| {
        inputs
            .iter()
            .all(|map| plain(map, kind).is_some_and(|v| v.is_some()))
    };
    if !all(0) && (list.is_some() || !all(0x17)) {
        return None;
    }
    // A shared wallet keeps a place for its signature.
    if list.is_some() && inputs.iter().any(|map| map.len() == 40) {
        return None;
    }
    let mut spent = vec![];
    for (input, map) in tx.input.iter().zip(inputs) {
        let coin = coin(map, input.previous_output)?;
        // The signature could be a proof of BIP-322.
        if coin.value == Amount::ZERO {
            return None;
        }
        let key = owner(map, true, &coin.script_pubkey)??;
        let all = [!key.path.taproot as u8, 0, 0, 0];
        if plain(map, 3)?.is_some_and(|kind| kind[..] != all) {
            return None;
        }
        spent.push((coin, key));
    }
    let used: Vec<_> = spent.iter().map(|(_, key)| key.path).collect();
    let near = |path: KeyPath| {
        let same = |p: &KeyPath| (p.account, p.taproot) == (path.account, path.taproot);
        path.change
            && path.index < 100_000
            && used.iter().all(same)
            && used
                .iter()
                .any(|p| path.index as u64 <= p.index as u64 + 100)
    };
    let mut to = vec![];
    for (output, map) in tx.output.iter().zip(outputs) {
        let script = &output.script_pubkey;
        let address = || {
            Some(
                Address::from_script(script, Network::Testnet)
                    .ok()?
                    .to_string(),
            )
        };
        to.push(match owner(map, false, script)? {
            Some(key) if near(key.path) => To::Change(key.path),
            Some(key) => To::Own(key.path, address()?),
            None if script.is_op_return() => To::Data(script.as_bytes()[1..].to_vec()),
            None => To::Address(address()?),
        });
    }
    let sum = |list: &mut dyn Iterator<Item = &TxOut>| {
        list.map(|o| o.value.to_sat() as u128).sum::<u128>()
    };
    let total_in = sum(&mut spent.iter().map(|(coin, _)| coin));
    let covered = total_in <= core::MAX_MONEY as u128 && sum(&mut tx.output.iter()) <= total_in;
    covered.then_some(Expected {
        maps,
        tx,
        spent,
        to,
        height,
        delay,
        threshold: list.map(|list| list.threshold),
    })
}

pub type Page = (String, Vec<String>);

fn bitcoins(satoshis: u64) -> String {
    format!(
        "{:.8} BTC",
        Amount::from_sat(satoshis).display_in(Denomination::Bitcoin)
    )
}

pub fn cut(text: &str, size: usize) -> Vec<String> {
    text.as_bytes()
        .chunks(size)
        .map(|row| String::from_utf8(row.to_vec()).unwrap())
        .collect()
}

/// Rows of 16 characters, in groups of four.
fn groups(text: &str) -> Vec<String> {
    cut(text, 16)
        .iter()
        .map(|row| cut(row, 4).join(" "))
        .collect()
}

pub fn words(rows: &[&str]) -> Vec<String> {
    rows.iter().map(|row| row.to_string()).collect()
}

/// Everything that the user must see, in this order.
pub fn pages(expected: &Expected) -> Vec<Page> {
    let mut pages = vec![];
    let mut topic = |title: &str, rows: Vec<String>| {
        pages.extend(
            rows.chunks(6)
                .map(|rows| (title.to_string(), rows.to_vec())),
        );
    };
    let place = |path: &KeyPath| {
        let KeyPath {
            taproot,
            account,
            change,
            index,
        } = *path;
        let (purpose, script) = match (expected.threshold, taproot) {
            (Some(_), _) => (48, "2h/"),
            (_, true) => (86, ""),
            _ => (84, ""),
        };
        let change = change as u8;
        cut(
            &format!("m/{purpose}h/1h/{account}h/{script}{change}/{index}"),
            20,
        )
    };
    if let Some((required, count)) = expected.threshold {
        let rows = [
            &format!("{required} of {count}"),
            "This device adds",
            "one signature.",
            "Other signatures",
            "are not checked.",
        ];
        topic("Shared wallet", words(&rows));
    }
    let (mut change, mut own, mut others, mut data) = (0, 0, 0, 0);
    for (i, (output, to)) in expected.tx.output.iter().zip(&expected.to).enumerate() {
        let amount = output.value.to_sat();
        let (word, sum, rows) = match to {
            To::Change(path) => (
                "change",
                &mut change,
                [vec!["comes back to you at".into()], place(path)],
            ),
            To::Own(path, address) => ("yourself", &mut own, [groups(address), place(path)]),
            To::Address(address) => ("payment", &mut others, [groups(address), vec![]]),
            To::Data(bytes) => {
                let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
                (
                    "data",
                    &mut data,
                    [vec!["is lost, with data".into()], groups(&hex)],
                )
            }
        };
        *sum += amount;
        let title = format!("Output {} of {}: {word}", i + 1, expected.to.len());
        topic(&title, [vec![bitcoins(amount)], rows.concat()].concat());
    }
    let spent: u64 = expected
        .spent
        .iter()
        .map(|(coin, _)| coin.value.to_sat())
        .sum();
    let fee = spent - change - own - others - data;
    // What goes to others, and only without any such address what goes to our own.
    let pays_others = expected.to.iter().any(|to| matches!(to, To::Address(_)));
    let paid = if pays_others { others } else { own };
    let [fee_text, paid_text] = [fee, paid].map(bitcoins);
    let [others, own] = [others + data, own].map(bitcoins);
    topic(
        "Totals",
        words(&[
            "To others",
            &others,
            "To you besides change",
            &own,
            "Fee",
            &fee_text,
        ]),
    );
    if fee as u128 * 100 > paid as u128 * 5 {
        let rows = [
            "The fee is above 5 %",
            "of what is paid.",
            "Fee",
            &fee_text,
            "Paid",
            &paid_text,
        ];
        topic("Warning: high fee", words(&rows));
    }
    if expected.to.iter().any(|to| matches!(to, To::Own(..))) {
        let rows = [
            "An output pays one of",
            "your own addresses,",
            "but it is not where",
            "change should go.",
        ];
        topic("Warning: not change", words(&rows));
    }
    if !pays_others {
        topic(
            "Warning: no payment",
            words(&["No output pays", "anybody else."]),
        );
    }
    if expected.height != 0 {
        let rows = [
            "The network accepts",
            "this payment only",
            "after block",
            &expected.height.to_string(),
            "If it has not arrived",
            "do not pay again.",
        ];
        topic("Block height", words(&rows));
    }
    if expected.delay != 0 {
        let rows = [
            "This payment may wait",
            "until one coin has",
            &expected.delay.to_string(),
            "confirmations.",
            "If it has not arrived",
            "do not pay again.",
        ];
        topic("Age of the coins", words(&rows));
    }
    topic(
        "Sign this transaction?",
        words(&["You have now seen all", "there is to see."]),
    );
    pages
}

/// Whether this is a signature for one input of this transaction, by the `bitcoin` crate.
pub fn verifies(value: &[u8], file: &Expected, i: usize) -> bool {
    let (coin, key) = &file.spent[i];
    let coins: Vec<_> = file.spent.iter().map(|(coin, _)| coin).collect();
    let mut cache = SighashCache::new(&file.tx);
    let library = &WALLET.library;
    if key.path.taproot {
        let kind = TapSighashType::Default;
        let digest = cache.taproot_key_spend_signature_hash(i, &Prevouts::All(&coins), kind);
        let message = Message::from_digest(digest.unwrap().to_byte_array());
        let public = XOnlyPublicKey::from_slice(&coin.script_pubkey.as_bytes()[2..]).unwrap();
        let signature = schnorr::Signature::from_slice(value);
        return signature.is_ok_and(|s| library.verify_schnorr(&s, &message, &public).is_ok());
    }
    let Some((1, der)) = value.split_last() else {
        return false;
    };
    let all = EcdsaSighashType::All;
    let digest = match &key.witness {
        Some(script) => cache
            .p2wsh_signature_hash(i, script, coin.value, all)
            .unwrap(),
        None => cache
            .p2wpkh_signature_hash(i, &coin.script_pubkey, coin.value, all)
            .unwrap(),
    };
    let message = Message::from_digest(digest.to_byte_array());
    let public = PublicKey::from_slice(&key.public).unwrap();
    // The library refuses a large s.
    ecdsa::Signature::from_der(der)
        .is_ok_and(|s| library.verify_ecdsa(&message, &s, &public).is_ok())
}

/// Each input has one more field with a good signature, and nothing else is new.
pub fn check_signed(signed: &[u8], expected: &Expected) {
    let mut maps = split(signed).expect("the signed file cannot be read");
    for (i, (_, key)) in expected.spent.iter().enumerate() {
        let (name, value) = maps[1 + i].pop().unwrap();
        assert!(verifies(&value, expected, i), "a wrong signature");
        let right = match key.path.taproot {
            true => vec![0x13],
            false => [&[2], &key.public[..]].concat(),
        };
        assert_eq!(name, right);
    }
    assert!(
        maps == expected.maps,
        "more has changed than the signatures"
    );
}

/// The outputs, from nothing but what the pages say. If they are those of the transaction, no two different
/// ones look the same.
fn outputs(pages: &[Page], list: Option<&List>) -> Vec<TxOut> {
    let mut texts: Vec<(&str, Vec<&str>)> = vec![];
    for (title, rows) in pages
        .iter()
        .filter(|(title, _)| title.starts_with("Output "))
    {
        if texts.last().is_none_or(|(last, _)| last != title) {
            texts.push((title, vec![]));
        }
        texts
            .last_mut()
            .unwrap()
            .1
            .extend(rows.iter().map(String::as_str));
    }
    let path = |rows: &[&str]| {
        let text = rows.concat();
        let numbers: Vec<u32> = text
            .split(['/', 'h'])
            .filter_map(|n| n.parse().ok())
            .collect();
        let (purpose, account, change, index) = match numbers[..] {
            [purpose, 1, account, change, index] => (purpose, account, change, index),
            [48, 1, account, 2, change, index] => (48, account, change, index),
            _ => panic!("{text} is no path"),
        };
        assert_eq!(purpose == 48, list.is_some());
        let path = KeyPath {
            taproot: purpose == 86,
            account,
            change: change == 1,
            index,
        };
        let key = list.map_or_else(|| WALLET.key(path), |list| list.key(path));
        assert!(key.path == path, "another account");
        key.script
    };
    let one = |(title, rows): &(&str, Vec<&str>)| {
        let amount = rows[0].strip_suffix(" BTC").unwrap();
        let start = rows
            .iter()
            .position(|row| row.starts_with("m/"))
            .unwrap_or(rows.len());
        let letters = |rows: &[&str]| rows.concat().replace(' ', "");
        let script = match title.rsplit(' ').next().unwrap() {
            "change" => path(&rows[start..]),
            "data" => {
                let hex = letters(&rows[2..]);
                let byte = |i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap();
                ScriptBuf::from_bytes(
                    [0x6a]
                        .into_iter()
                        .chain((0..hex.len() / 2).map(byte))
                        .collect(),
                )
            }
            kind => {
                let address: Address<_> = letters(&rows[1..start]).parse().unwrap();
                let script = address
                    .require_network(Network::Testnet)
                    .unwrap()
                    .script_pubkey();
                assert!(
                    kind == "payment" || script == path(&rows[start..]),
                    "two places for one output"
                );
                script
            }
        };
        let value = Amount::from_str_in(amount, Denomination::Bitcoin).unwrap();
        TxOut {
            value,
            script_pubkey: script,
        }
    };
    texts.iter().map(one).collect()
}

// ---- The signer ----

pub struct Outcome {
    pub pages: Vec<Page>,
    pub signed: Result<Vec<u8>, Refusal>,
}

const FILL: u8 = 0xe7;

/// Goes through all pages, approves on the last one and signs.
macro_rules! read_and_sign {
    ($file:expr, $session:expr, $answer:ident) => {{
        let mut session = $session?;
        let text = |t: core::Text| String::from_utf8(t.as_bytes().to_vec()).unwrap();
        let mut pages = vec![];
        let request = loop {
            let page = session.page()?;
            let mut rows = page.rows.map(text).to_vec();
            rows.retain(|row| !row.is_empty());
            pages.push((text(page.title), rows));
            let last = pages.len() == session.page_count();
            let key = if last {
                core::Key::Approve
            } else {
                core::Key::Next
            };
            session = match session.press(key) {
                $answer::Reading(session) => session,
                $answer::Approved(request) if last => break request,
                _ => panic!("the session has ended early"),
            };
        };
        let count = request.input_count();
        let mut out = vec![FILL; $file.len() + 109 * count];
        let mut signatures = vec![core::Signature::EMPTY; count];
        let result = request.sign(&WALLET.curve, &mut signatures, &mut out);
        (pages, result, out)
    }};
}

/// Gives a file to the core as the program does. `space` may hold anything.
pub fn sign(
    file: &[u8],
    shared: Option<&SharedWallet>,
    space: &mut [WalletKey],
) -> Result<Outcome, Refusal> {
    let psbt = core::Psbt::parse(file)?;
    let curve = &WALLET.curve;
    let (pages, result, mut out) = match shared {
        Some(wallet) => {
            let review = SharedReview::new(curve, wallet, psbt, space)?;
            read_and_sign!(file, SharedPaymentSession::new(review), SharedPaymentAnswer)
        }
        None => {
            let review = core::Review::new(curve, &WALLET.core, psbt, space)?;
            read_and_sign!(file, core::Session::new(review), Answer)
        }
    };
    let used = *result.as_ref().unwrap_or(&out.len());
    assert!(
        out[used..].iter().all(|b| *b == FILL),
        "bytes behind the signed file"
    );
    no_secret(file, &out[..used], &pages);
    out.truncate(used);
    Ok(Outcome {
        pages,
        signed: result.map(|_| out),
    })
}

/// The words are nowhere, unless whoever made the file knows them. [`check_signed`] knows every byte of a
/// signed file, so this is for the memory after a refusal and for the pages.
fn no_secret(file: &[u8], out: &[u8], pages: &[Page]) {
    let has = |bytes: &[u8], secret: &[u8]| bytes.windows(secret.len()).any(|w| w == secret);
    for secret in [&WORDS.as_bytes()[..12], PASSPHRASE.as_bytes()] {
        assert!(
            !has(out, secret) || has(file, secret),
            "the words are in the file"
        );
    }
    let seen: String = pages
        .iter()
        .map(|(title, rows)| title.clone() + &rows.concat())
        .collect();
    assert!(!seen.contains("legal winner"));
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    let (file, good) = build(&mut input, None);
    check(&file, good, None);
}

/// What holds for every file. `good` says that the signer has to take it.
pub fn check(file: &[u8], good: bool, shared: Option<(&List, &SharedWallet)>) {
    let (list, wallet) = shared.unzip();
    let mut space = vec![WalletKey::EMPTY; 128];
    let ours = sign(file, wallet, &mut space);
    // Once more, with what the first time has left in the memory.
    space.rotate_left(1);
    let again = sign(file, wallet, &mut space);
    let (ours, expected) = match (ours, judge(file, list)) {
        (Err(first), None) => {
            assert!(!good, "a good file is refused");
            return assert!(again.err() == Some(first));
        }
        (Ok(ours), Some(expected)) => (ours, expected),
        (ours, _) => panic!(
            "only one of both takes the file; the signer does: {}",
            ours.is_ok()
        ),
    };
    let again = again.ok().expect("refused the second time");
    assert!(
        again.pages == ours.pages && again.signed == ours.signed,
        "two answers for one file"
    );
    assert_eq!(ours.pages, pages(&expected));
    assert_eq!(outputs(&ours.pages, list), expected.tx.output);
    match ours.signed {
        Ok(signed) => check_signed(&signed, &expected),
        Err(refusal) => {
            assert!(refusal == Refusal::AlreadySigned);
            let has = |(map, (_, key)): (&Map, &(TxOut, Key))| {
                let name = if key.path.taproot {
                    vec![0x13]
                } else {
                    [&[2], &key.public[..]].concat()
                };
                map.iter().any(|(other, _)| *other == name)
            };
            assert!(expected.maps[1..].iter().zip(&expected.spent).any(has));
        }
    }
}
