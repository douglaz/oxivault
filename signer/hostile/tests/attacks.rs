//! A dishonest computer that knows what it wants. It asks for many signatures, each time with a file that
//! differs in one thing, and tries to join what it gets to a payment that nobody has seen.

use bitcoin::consensus::serialize;
use bitcoin::hashes::Hash;
use bitcoin::{
    absolute, transaction, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid, Witness,
};
use oxivault_signer_core::{KeyPath, Refusal, WalletKey};
use oxivault_signer_hostile::payment::{
    an_output, check, join, judge, sign, split, verifies, Expected, Map, Page,
};
use oxivault_signer_hostile::wallet::WALLET;

/// A payment before it is a file.
#[derive(Clone)]
struct Plan {
    version: i32,
    lock_time: u32,
    coins: Vec<Coin>,
    /// Each with the key that the file claims for it.
    outputs: Vec<(TxOut, Option<KeyPath>)>,
    /// Whether the file has the transactions that the coins come from.
    whole: bool,
}

#[derive(Clone)]
struct Coin {
    path: KeyPath,
    amount: u64,
    /// What the file says beside the transaction that the coin comes from.
    told: u64,
    /// Which transaction it comes from.
    source: u8,
    sequence: u32,
}

fn path(taproot: bool, change: bool, index: u32) -> KeyPath {
    KeyPath {
        taproot,
        account: 0,
        change,
        index,
    }
}

fn coin(taproot: bool, index: u32, amount: u64) -> Coin {
    let sequence = 0xffff_fffd;
    Coin {
        path: path(taproot, false, index),
        amount,
        told: amount,
        source: index as u8,
        sequence,
    }
}

fn stranger(byte: u8) -> ScriptBuf {
    ScriptBuf::from_bytes([&[0, 20][..], &[byte; 20]].concat())
}

fn transaction(
    version: i32,
    lock_time: u32,
    coins: Vec<(OutPoint, u32)>,
    output: Vec<TxOut>,
) -> Transaction {
    let input = |(previous_output, sequence)| TxIn {
        previous_output,
        script_sig: ScriptBuf::new(),
        sequence: Sequence(sequence),
        witness: Witness::new(),
    };
    Transaction {
        version: transaction::Version(version),
        lock_time: absolute::LockTime::from_consensus(lock_time),
        input: coins.into_iter().map(input).collect(),
        output,
    }
}

impl Plan {
    fn maps(&self) -> Vec<Map> {
        let (mut points, mut inputs) = (vec![], vec![]);
        for coin in &self.coins {
            let key = WALLET.key(coin.path);
            let source = OutPoint {
                txid: Txid::from_byte_array([coin.source; 32]),
                vout: 0,
            };
            let paid = an_output(coin.amount, key.script.clone());
            let previous = transaction(2, 0, vec![(source, 0)], vec![paid]);
            points.push((
                OutPoint {
                    txid: previous.compute_txid(),
                    vout: 0,
                },
                coin.sequence,
            ));
            let told = an_output(coin.told, key.script.clone());
            let mut map = vec![(vec![1], serialize(&told))];
            if self.whole {
                map.insert(0, (vec![0], serialize(&previous)));
            }
            map.extend(WALLET.claim(true, &key));
            inputs.push(map);
        }
        let paid = self
            .outputs
            .iter()
            .map(|(output, _)| output.clone())
            .collect();
        let unsigned = transaction(self.version, self.lock_time, points, paid);
        let claims = |(_, path): &(TxOut, Option<KeyPath>)| match path {
            Some(path) => WALLET.claim(false, &WALLET.key(*path)),
            None => vec![],
        };
        let outputs = self.outputs.iter().map(claims);
        [vec![(vec![0], serialize(&unsigned))]]
            .into_iter()
            .chain(inputs)
            .chain(outputs)
            .collect()
    }
}

/// What the computer has after the user has said yes.
struct Got {
    name: String,
    pages: Vec<Page>,
    file: Expected,
    signatures: Vec<Vec<u8>>,
}

/// Nothing, if the signer refuses. Whatever it does is checked as for any other file.
fn ask(name: &str, plan: &Plan) -> Option<Got> {
    let file = join(&plan.maps());
    check(&file, false);
    let outcome = sign(&file, &mut vec![WalletKey::EMPTY; 128]).ok()?;
    let maps = split(&outcome.signed.ok()?).unwrap();
    let signatures = maps[1..=plan.coins.len()]
        .iter()
        .map(|map| map.last().unwrap().1.clone());
    let (signatures, file) = (signatures.collect(), judge(&file).unwrap());
    Some(Got {
        name: name.into(),
        pages: outcome.pages,
        file,
        signatures,
    })
}

/// Two coins of 1 BTC each, to a stranger and back.
fn plan(kinds: [bool; 2], whole: bool) -> Plan {
    let change = path(kinds[0], true, 1);
    let outputs = vec![
        (an_output(150_000_000, stranger(7)), None),
        (
            an_output(49_990_000, WALLET.key(change).script),
            Some(change),
        ),
    ];
    let coins = vec![
        coin(kinds[0], 0, 100_000_000),
        coin(kinds[1], 1, 100_000_000),
    ];
    Plan {
        version: 2,
        lock_time: 0,
        coins,
        outputs,
        whole,
    }
}

/// Everything that a file can say otherwise, one thing at a time.
fn variants(base: &Plan) -> Vec<(&'static str, Plan)> {
    let with = |change: &dyn Fn(&mut Plan)| {
        let mut plan = base.clone();
        change(&mut plan);
        plan
    };
    let far = path(base.coins[0].path.taproot, true, 9);
    vec![
        ("nothing", base.clone()),
        ("version", with(&|p| p.version = 1)),
        ("first sequence", with(&|p| p.coins[0].sequence = 0)),
        (
            "last sequence",
            with(&|p| p.coins[1].sequence = 0xffff_ffff),
        ),
        ("order of coins", with(&|p| p.coins.reverse())),
        (
            "another coin of the same size",
            with(&|p| p.coins[1] = coin(p.coins[1].path.taproot, 2, 100_000_000)),
        ),
        ("same key, another coin", with(&|p| p.coins[1].source = 77)),
        ("order of outputs", with(&|p| p.outputs.reverse())),
        (
            "one satoshi",
            with(&|p| p.outputs[0].0.value -= bitcoin::Amount::ONE_SAT),
        ),
        (
            "another stranger",
            with(&|p| p.outputs[0].0.script_pubkey = stranger(8)),
        ),
        ("no change", with(&|p| drop(p.outputs.pop()))),
        (
            "change elsewhere",
            with(&|p| p.outputs[1] = (an_output(49_990_000, WALLET.key(far).script), Some(far))),
        ),
        ("one more coin", with(&|p| p.coins.push(coin(true, 3, 5)))),
        ("smaller coin", with(&|p| p.coins[0].amount = 90_000_000)),
        ("coin told smaller", with(&|p| p.coins[0].told = 60_000_000)),
        ("coin told larger", with(&|p| p.coins[1].told = 300_000_000)),
        (
            "other kind of coin",
            with(&|p| p.coins[1].path.taproot = !p.coins[1].path.taproot),
        ),
    ]
}

/// BIP-143 signs only the amount of its own coin, so a computer that lies about one coin in each of two files
/// could join the signatures to a payment with a huge fee. The signer must not let any signature of one file
/// be good for another one.
#[test]
fn no_signature_is_good_for_another_payment() {
    for (kinds, whole) in [
        ([false, false], true),
        ([true, true], true),
        ([true, true], false),
        ([false, true], true),
        ([false, false], false),
    ] {
        let base = plan(kinds, whole);
        let got: Vec<Got> = variants(&base)
            .iter()
            .filter_map(|(name, plan)| ask(name, plan))
            .collect();
        let names: Vec<_> = got.iter().map(|got| got.name.as_str()).collect();
        // BIP-341 signs all amounts, so only there may a file tell them without a proof.
        let lies = names.contains(&"coin told smaller") || names.contains(&"coin told larger");
        assert_eq!(lies, !whole && kinds == [true, true], "{names:?}");
        assert_eq!(got.is_empty(), !whole && kinds != [true, true], "{names:?}");
        for one in &got {
            for other in &got {
                let mut fits = 0;
                for signature in &one.signatures {
                    fits += (0..other.file.spent.len())
                        .filter(|i| verifies(signature, &other.file, *i))
                        .count();
                }
                let same = one.file.tx == other.file.tx && coins(one) == coins(other);
                let expected = if same { one.signatures.len() } else { 0 };
                assert_eq!(fits, expected, "{} for {}", one.name, other.name);
            }
        }
    }
}

fn coins(got: &Got) -> Vec<&TxOut> {
    got.file.spent.iter().map(|(coin, _)| coin).collect()
}

/// Two different digests must never be signed with one nonce, or the computer has the key.
#[test]
fn no_nonce_comes_twice() {
    let mut nonces = std::collections::HashMap::new();
    for kinds in [[false, false], [true, true], [false, true]] {
        // One key for both coins, so that the same key signs as often as possible.
        let mut base = plan(kinds, true);
        base.coins[1].path.index = 0;
        for (name, plan) in variants(&base) {
            let Some(got) = ask(name, &plan) else {
                continue;
            };
            for (i, signature) in got.signatures.iter().enumerate() {
                let taproot = got.file.spent[i].1.path.taproot;
                // Of a DER signature, r is what comes after its length.
                let r = if taproot {
                    &signature[..32]
                } else {
                    &signature[4..4 + signature[3] as usize]
                };
                let before = nonces.insert(r.to_vec(), signature.clone());
                assert!(
                    before.is_none_or(|before| before == *signature),
                    "{name}: a nonce comes twice"
                );
            }
        }
    }
    assert!(nonces.len() > 60);
}

fn review(plan: &Plan) -> Result<Vec<Page>, Refusal> {
    sign(&join(&plan.maps()), &mut vec![WalletKey::EMPTY; 128]).map(|outcome| outcome.pages)
}

#[test]
fn locks_are_shown_or_refused() {
    // An active time lock is refused even if the previous transactions are missing.
    for kinds in [[false; 2], [true; 2], [false, true]] {
        for whole in [true, false] {
            let mut timed = plan(kinds, whole);
            timed.lock_time = 2_000_000_000;
            assert!(matches!(review(&timed), Err(Refusal::TimeLock)));
        }
    }

    let mut payment = plan([false, true], true);
    let ordinary = review(&payment).ok().unwrap();
    payment.lock_time = 800_000;
    let pages = review(&payment).ok().unwrap();
    let mut expected = ordinary.clone();
    let rows = [
        "The network accepts",
        "this payment only",
        "after block",
        "800000",
        "If it has not arrived",
        "do not pay again.",
    ];
    expected.insert(
        ordinary.len() - 1,
        ("Block height".into(), rows.map(String::from).to_vec()),
    );
    assert_eq!(pages, expected);

    for coin in &mut payment.coins {
        coin.sequence = u32::MAX;
    }
    assert_eq!(review(&payment).ok().unwrap(), ordinary);

    // The longest delay in blocks, behind the height.
    payment.coins[0].sequence = 65_535;
    payment.coins[1].sequence = 7;
    let mut rows = rows.map(String::from).to_vec();
    rows[..4].clone_from_slice(
        &[
            "This payment may wait",
            "until one coin has",
            "65535",
            "confirmations.",
        ]
        .map(String::from),
    );
    expected.insert(ordinary.len(), ("Age of the coins".into(), rows));
    assert_eq!(review(&payment).ok().unwrap(), expected);
    payment.coins[1].sequence = 0x0040_0001;
    assert!(matches!(review(&payment), Err(Refusal::RelativeLock)));
}

/// With 2 BTC in and a fee of 0.06 BTC, the payment to the other wallet is 1 BTC.
#[test]
fn the_fee_page_counts_the_outside_address() {
    let mut payment = plan([false; 2], true);
    payment.coins[1].path.index = 99_999;
    payment.outputs[0].0.value = bitcoin::Amount::ONE_BTC;
    let paid = |pages: &[Page]| {
        let (_, rows) = pages
            .iter()
            .find(|(t, _)| t == "Warning: high fee")
            .unwrap();
        assert_eq!(rows[2..5], ["Fee", "0.06000000 BTC", "Paid"]);
        rows[5].clone()
    };
    for (index, kind) in [(99_999, "change"), (100_000, "yourself")] {
        let key = path(false, true, index);
        payment.outputs[1] = (an_output(94_000_000, WALLET.key(key).script), Some(key));
        let pages = review(&payment).ok().unwrap();
        assert_eq!(pages[1].0, format!("Output 2 of 2: {kind}"));
        assert_eq!(paid(&pages), "1.00000000 BTC");
    }
    // With only data and a payment to ourselves, only the latter counts.
    payment.outputs[0].0.script_pubkey = ScriptBuf::from_bytes(vec![0x6a]);
    assert_eq!(paid(&review(&payment).ok().unwrap()), "0.94000000 BTC");
}

/// A second payment using other coins can still show the same pages.
#[test]
fn what_the_pages_do_not_say() {
    let got = variants(&plan([false, true], true));
    let got: Vec<Got> = got
        .iter()
        .filter_map(|(name, plan)| ask(name, plan))
        .collect();
    let silent = got[1..]
        .iter()
        .filter(|other| other.pages == got[0].pages && other.file.tx != got[0].file.tx);
    let silent: Vec<_> = silent.map(|got| got.name.as_str()).collect();
    let known = [
        "version",
        "first sequence",
        "last sequence",
        "order of coins",
        "another coin of the same size",
        "same key, another coin",
    ];
    assert_eq!(silent, known);
}

/// Claims that a file makes about its outputs, and what the user reads about them.
#[test]
fn no_stranger_is_called_change() {
    let kinds = [false, false];
    let ours = path(false, true, 1);
    let titles = |change: &dyn Fn(&mut Plan, &mut Vec<Map>)| {
        let mut plan = plan(kinds, true);
        change(&mut plan, &mut vec![]);
        let mut maps = plan.maps();
        change(&mut plan, &mut maps);
        let file = join(&maps);
        check(&file, false);
        let outcome = sign(&file, &mut vec![WalletKey::EMPTY; 128]).ok()?;
        let mut titles: Vec<_> = outcome.pages.iter().map(|page| page.0.as_str()).collect();
        titles.dedup();
        let outputs = titles.iter().filter(|title| title.starts_with("Output "));
        let kinds: Vec<_> = outputs
            .filter_map(|title| title.rsplit(' ').next())
            .collect();
        Some(kinds.join(", "))
    };
    let claim = |path| WALLET.claim(false, &WALLET.key(path));
    let last = |maps: &mut Vec<Map>, map: Map| {
        maps.last_mut()
            .into_iter()
            .for_each(|last| *last = map.clone())
    };
    let says = |text: &str| Some(text.to_string());
    assert_eq!(titles(&|_, _| {}), says("payment, change"));
    // The key of the wallet's change, at the address of a stranger.
    assert_eq!(
        titles(&|_, maps| if maps.len() > 1 {
            maps[3] = claim(ours)
        }),
        None
    );
    // The right address with another path of the wallet, or with none.
    assert_eq!(
        titles(&|_, maps| last(maps, claim(path(false, true, 2)))),
        None
    );
    assert_eq!(
        titles(&|_, maps| last(maps, vec![])),
        says("payment, payment")
    );
    // Two claims for one output, or a claim of another kind.
    assert_eq!(
        titles(&|_, maps| last(maps, [claim(ours), claim(path(false, true, 2))].concat())),
        None
    );
    assert_eq!(
        titles(&|_, maps| last(maps, claim(path(true, true, 1)))),
        None
    );
    // Change that a wallet would not find: too far, on the branch for receiving, or in another account.
    for (path, title) in [
        (path(false, true, 101), "payment, change"),
        (path(false, true, 102), "payment, yourself"),
        (path(false, false, 1), "payment, yourself"),
        (path(true, true, 1), "payment, yourself"),
        (KeyPath { account: 1, ..ours }, "payment, yourself"),
    ] {
        let there = |plan: &mut Plan, _: &mut Vec<Map>| {
            plan.outputs[1] = (an_output(49_990_000, WALLET.key(path).script), Some(path));
        };
        assert_eq!(titles(&there), says(title));
    }
}

/// As many coins and outputs as there may be, and one more.
#[test]
fn at_the_limits() {
    for (coins, outputs, good) in [(64, 64, true), (65, 1, false), (1, 65, false)] {
        for taproot in [false, true] {
            let mut plan = plan([taproot; 2], true);
            plan.coins = (0..coins).map(|i| coin(taproot, i, 1000)).collect();
            plan.outputs = (0..outputs)
                .map(|i| (an_output(10, stranger(i as u8)), None))
                .collect();
            check(&join(&plan.maps()), good);
            assert_eq!(ask("many", &plan).is_some(), good);
        }
    }
}
