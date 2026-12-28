use super::*;

/// The amount and the kind of each output.
fn shown(review: &Review) -> Vec<(u64, std::string::String)> {
    let text = |t: Text| std::string::String::from_utf8(t.as_bytes().to_vec()).unwrap();
    let outputs = (0..review.output_count()).map(|i| review.output(i).ok().unwrap());
    outputs
        .map(|o| match o.destination {
            Destination::Change(path) => (o.amount, std::format!("change {}", path.index)),
            Destination::OwnAddress(path, t) => {
                (o.amount, std::format!("own {} {}", path.index, text(t)))
            }
            Destination::Address(t) => (o.amount, text(t)),
            Destination::Data(data) => (o.amount, std::format!("data {data:?}")),
        })
        .collect()
}

/// To others, to ourselves, and the fee.
fn totals(review: &Review) -> [u64; 3] {
    [
        review.total_to_others(),
        review.total_to_ourselves(),
        review.fee(),
    ]
}

const SHOP: &str = "tb1qhwamhwamhwamhwamhwamhwamhwamhwamnuf33s";

#[test]
fn shows_every_output_and_says_what_to_sign() {
    Case::new().check(|review| {
        let review = review.ok().unwrap();
        let expected = [(70_000, SHOP.into()), (39_000, "change 14".into())];
        assert_eq!(shown(&review), expected);
        assert_eq!(review.output(2).err(), Some(Refusal::OutOfRange));
        assert_eq!(totals(&review), [70_000, 0, 1_000]);

        let request = review.decide(Decision::Approve).ok().unwrap();
        assert_eq!(request.input_count(), 2);
        let keys = [0, 1].map(|i| request.to_sign(i).ok().unwrap().key.public_key);
        assert_eq!(keys, [[1; 33], [2; 33]]);
        assert_eq!(request.to_sign(2).err(), Some(Refusal::OutOfRange));
    });
    let rejected = Case::new().check(|r| r.ok().unwrap().decide(Decision::Reject).err());
    assert_eq!(rejected, Some(Refusal::Rejected));
}

/// Nothing of this is change, and all of it is shown.
#[test]
fn shows_payments_to_ourselves_and_data() {
    let mut case = Case::new();
    case.outputs[0] = (0, vec![0x6a, 2, 7, 7]);
    // Change without a claim, and an address on the receiving branch.
    case.maps[3].clear();
    case.outputs.push((30_000, own(5)));
    case.maps.push(vec![claim(2, 5)]);
    case.check(|review| {
        let review = review.ok().unwrap();
        let shown = shown(&review);
        assert_eq!(shown[0], (0, "data [2, 7, 7]".into()));
        assert!(shown[1].1.starts_with("tb1q"), "{shown:?}");
        assert!(shown[2].1.starts_with("own 5 tb1q"), "{shown:?}");
        assert_eq!(totals(&review), [39_000, 30_000, 41_000]);
    });
}

/// What the second output is, if it pays the key at this path. The inputs use the indexes 1 and 2 of
/// account 0, or account 1 for the second one.
fn output_at(path: KeyPath, second_account: u32) -> (std::string::String, [u64; 3]) {
    let mut case = Case::new();
    case.keys[1].path.account = second_account;
    case.maps[1][1].1[12] = second_account as u8;
    let key = case.keys.last_mut().unwrap();
    key.path = path;
    let numbers = [HARDENED + path.account, path.change as u32, path.index];
    let numbers: Vec<u8> = numbers.iter().flat_map(|n| n.to_le_bytes()).collect();
    case.maps[3][0].1.splice(12.., numbers);
    case.check(|review| {
        let review = review.ok().unwrap();
        (shown(&review).remove(1).1, totals(&review))
    })
}

#[test]
fn change_stays_close_to_the_inputs() {
    let at = |account, change, index| KeyPath {
        taproot: false,
        account,
        change,
        index,
    };
    let legacy = at(0, true, 0);
    let taproot = KeyPath {
        taproot: true,
        ..legacy
    };
    let limit = crate::change::ChangeLimit::new().with_input(taproot);
    assert!(limit.allows(taproot));
    assert!(!limit.allows(legacy));
    let far = limit.with_input(KeyPath {
        index: 2_000_000_000,
        ..taproot
    });
    for index in [99_999, 100_000, 2_000_000_100] {
        assert_eq!(far.allows(KeyPath { index, ..taproot }), index < 100_000);
    }
    let mixed = limit.with_input(legacy);
    assert!(!mixed.allows(legacy) && !mixed.allows(taproot));

    for index in [0, 2, 101, 102] {
        let (kind, sums) = output_at(at(0, true, index), 0);
        assert_eq!(kind, std::format!("change {index}"));
        assert_eq!(sums, [70_000, 0, 1_000]);
    }
    let last = HARDENED - 1;
    for (path, second_account) in [
        (at(0, true, 103), 0),
        (at(0, true, last), 0),
        (at(1, true, 0), 0),
        (at(0, false, 0), 0),
        // The inputs use two accounts, so nothing is change.
        (at(0, true, 0), 1),
        (at(1, true, 0), 1),
    ] {
        let (kind, sums) = output_at(path, second_account);
        assert!(kind.starts_with(&std::format!("own {} tb1q", path.index)));
        assert_eq!(sums, [70_000, 39_000, 1_000]);
    }
}

#[test]
fn refuses_wrong_inputs() {
    let twice = refusal(|c| {
        c.inputs[1] = c.inputs[0].clone();
        c.maps[1] = c.maps[0].clone();
    });
    assert_eq!(twice, Some(Refusal::DuplicateInput));
    let missing = refusal(|c| drop(c.maps[1].remove(0)));
    assert_eq!(missing, Some(Refusal::NoPreviousTransaction));
    let another = refusal(|c| c.maps[1][0].1 = first());
    assert_eq!(another, Some(Refusal::PreviousTransactionMismatch));
    let index = refusal(|c| c.inputs[0].1 = 2);
    assert_eq!(index, Some(Refusal::PreviousOutputMissing));
    let unclaimed = refusal(|c| drop(c.maps[0].remove(1)));
    assert_eq!(unclaimed, Some(Refusal::InputNotOurs));
    let no_outputs = refusal(|c| {
        c.outputs.clear();
        c.maps.truncate(2);
    });
    assert_eq!(no_outputs, Some(Refusal::NoOutputs));
    let no_address = refusal(|c| c.outputs[0].1 = vec![0x51]);
    assert_eq!(no_address, Some(Refusal::NoAddress));
}

/// The file says that the first coin is worth less, so that the fee looks smaller.
#[test]
fn refuses_an_understated_input_amount() {
    let utxo = |amount: u64, script: Vec<u8>| {
        let value = [&amount.to_le_bytes()[..], &compact(script.len()), &script].concat();
        refusal(|c| c.maps[0].push((vec![1], value)))
    };
    assert_eq!(utxo(60_000, own(1)), None);
    assert_eq!(utxo(59_000, own(1)), Some(Refusal::WitnessUtxoMismatch));
    assert_eq!(utxo(60_000, own(2)), Some(Refusal::WitnessUtxoMismatch));
}

#[test]
fn signs_nothing_but_the_whole_transaction() {
    let asked = |value: &[u8]| refusal(|c| c.maps[1].push((vec![3], value.to_vec())));
    assert_eq!(asked(&[1, 0, 0, 0]), None);
    for other in [0, 2, 3, 0x81] {
        let refused = asked(&[other, 0, 0, 0]);
        assert_eq!(refused, Some(Refusal::UnexpectedSighashType));
    }
    assert_eq!(asked(&[1, 0, 0]), Some(Refusal::Truncated));
}

/// The first output pays the shop, the second the wallet. Each change makes one claim false.
#[test]
fn a_false_claim_refuses_the_file() {
    let fake = refusal(|c| c.maps[2] = vec![claim(2, 14)]);
    assert_eq!(fake, Some(Refusal::ScriptMismatch));
    let two = refusal(|c| c.maps[3].push(claim(2, 5)));
    assert_eq!(two, Some(Refusal::TwoClaims));
    let unknown = refusal(|c| c.maps[3] = vec![claim(2, 15)]);
    assert_eq!(unknown, Some(Refusal::KeyMismatch));
    // The key 5 is known, but for another path.
    let swapped = refusal(|c| c.maps[3][0].1 = derivation(5));
    assert_eq!(swapped, Some(Refusal::KeyMismatch));

    // The numbers of the path start behind the fingerprint. The last byte of each one is its highest.
    let path = |at: usize, byte: u8| refusal(|c| c.maps[3][0].1[at] = byte);
    for (at, byte) in [(4, 44), (4, 86), (8, 0), (15, 0), (16, 2), (23, 0x80)] {
        assert_eq!(path(at, byte), Some(Refusal::UnexpectedPath), "{at}");
    }
    // Somebody else's claim is not about this wallet.
    assert_eq!(path(0, 0), None);
}

#[test]
fn reads_previous_transactions_with_witness_data() {
    let plain = first();
    let end = plain.len() - 4;
    let with = |flag: u8, witness: &[u8]| {
        let tx = [
            &plain[..4],
            &[0, flag],
            &plain[4..end],
            witness,
            &plain[end..],
        ]
        .concat();
        refusal(|c| c.maps[0][0].1 = tx)
    };
    assert_eq!(with(1, &[1, 2, 7, 7]), None);
    assert_eq!(with(1, &[0]), Some(Refusal::EmptyWitness));
    assert_eq!(with(2, &[1, 2, 7, 7]), Some(Refusal::NoInputs));
}

#[test]
fn refuses_wrong_amounts() {
    let amounts = |a: u64, b: u64| {
        refusal(|c| {
            c.outputs[0].0 = a;
            c.outputs[1].0 = b;
        })
    };
    assert_eq!(amounts(110_000, 0), None);
    let more = amounts(110_000, 1);
    assert_eq!(more, Some(Refusal::OutputsExceedInputs));
    for (a, b) in [(MAX_MONEY + 1, 0), (MAX_MONEY, 1), (u64::MAX, 1)] {
        assert_eq!(amounts(a, b), Some(Refusal::AmountTooLarge));
    }
    let rich = refusal(|c| {
        let tx = transaction(&[([8; 32], 0, vec![])], &[(MAX_MONEY, own(2))]);
        c.inputs[1].0 = hash256(&tx);
        c.maps[1][0].1 = tx;
    });
    assert_eq!(rich, Some(Refusal::AmountTooLarge));
}

#[test]
fn one_origin_across_both_field_types() {
    let mut case = Case::new();
    let key = &mut case.keys[3];
    key.path.taproot = true;
    key.tap_script = [7; 34];
    key.tap_script[..2].copy_from_slice(&[0x51, 32]);
    case.outputs[1].1 = key.tap_script.to_vec();
    let mut path = derivation(14);
    path[4] = 86;
    path.insert(0, 0);
    let x = &key.public_key[1..];
    case.maps[3] = vec![([&[7][..], x].concat(), path), (vec![5], x.to_vec())];
    case.check(|r| {
        let review = r.ok().unwrap();
        assert!(shown(&review)[1].1.starts_with("own 14 tb1p"));
    });
    for extra in [claim(2, 14), (vec![6], vec![])] {
        case.maps[3].push(extra);
        case.check(|r| assert!(r.is_err()));
        case.maps[3].pop();
    }
    for (field, byte) in [(0, 0), (0, 5), (1, 31)] {
        case.maps[3][field].1[byte] ^= 1;
        case.check(|r| assert!(r.is_err()));
        case.maps[3][field].1[byte] ^= 1;
    }
    case.outputs[1].1[33] ^= 1;
    case.check(|r| assert!(r.is_err()));
}

/// Neither approval may rely on the other input's witness amount. A valid
/// signature for just the accurately valued input would be enough to keep.
#[test]
fn previous_transactions_cover_the_whole_payment() {
    for i in [0, 1] {
        let denied = refusal(|c| {
            let mut value = [59_500u64, 49_500][i].to_le_bytes().to_vec();
            value.push(22);
            value.extend(own(i as u8 + 1));
            c.maps[i][0] = (vec![1], value);
        });
        assert_eq!(denied, Some(Refusal::NoPreviousTransaction));
    }
}
