use super::*;

#[test]
fn reads_the_transaction_in_a_file() {
    let file = Case::new().file();
    let psbt = Psbt::parse(&file).ok().unwrap();
    let tx = psbt.transaction();
    assert_eq!((tx.version(), tx.lock_time()), (2, 800_000));
    assert_eq!((tx.input_count(), tx.output_count()), (2, 2));
    let input = tx.input(1).ok().unwrap();
    assert_eq!((input.txid, input.vout), (hash256(&second()), 0));
    assert_eq!(tx.output(1).ok().unwrap().amount, 39_000);
    assert_eq!(tx.input(2).err(), Some(Refusal::OutOfRange));
    assert_eq!(tx.output(2).err(), Some(Refusal::OutOfRange));
}

#[test]
fn refuses_files_with_another_shape() {
    let file = Case::new().file();
    for length in 5..file.len() {
        let refused = Psbt::parse(&file[..length]).err();
        assert_eq!(refused, Some(Refusal::Truncated), "{length} bytes");
    }
    let refused = Psbt::parse(&[&file[..4], &[0xfe], &file[5..]].concat()).err();
    assert_eq!(refused, Some(Refusal::NotAPsbt));

    assert_eq!(refusal(|_| {}), None);
    assert_eq!(refusal(|c| c.maps[3].push((vec![9], vec![]))), None);
    let duplicate = refusal(|c| c.maps[2] = vec![(vec![9], vec![]); 2]);
    assert_eq!(duplicate, Some(Refusal::DuplicateKey));
    let many = |n: u8| refusal(|c| c.maps[1] = (0..n).map(|i| (vec![0x20, i], vec![])).collect());
    assert_eq!(many(100), Some(Refusal::NoPreviousTransaction));
    assert_eq!(many(101), Some(Refusal::TooManyFields));
    assert_eq!(refusal(|c| drop(c.maps.pop())), Some(Refusal::Truncated));
    let trailing = refusal(|c| c.maps.push(vec![]));
    assert_eq!(trailing, Some(Refusal::TrailingBytes));
    let data = refusal(|c| c.global.push((vec![0, 1], vec![])));
    assert_eq!(data, Some(Refusal::UnexpectedKeyData));
    let empty = Psbt::parse(b"psbt\xff\0").err();
    assert_eq!(empty, Some(Refusal::NoUnsignedTransaction));
    let version = |n| refusal(|c| c.global.push((vec![0xfb], vec![n, 0, 0, 0])));
    assert_eq!(version(0), None);
    assert_eq!(version(1), Some(Refusal::UnknownPsbtVersion));
    assert_eq!(version(2), Some(Refusal::PsbtVersion2));
}

#[test]
fn compact_sizes_must_be_minimal() {
    // Script lengths on both sides of each boundary, and the longer forms of the smaller one.
    for length in [0xfc, 0xfd, 0xffff, 0x1_0000] {
        let script = vec![0x51; length];
        let mut case = Case::new();
        case.outputs[0].1 = script;
        let file = case.file();
        let tx = Psbt::parse(&file).ok().unwrap().transaction();
        assert_eq!(tx.output(0).ok().unwrap().script.len(), length);
    }
    for length in [
        &[0xfd, 0xfc, 0][..],
        &[0xfe, 0xff, 0xff, 0, 0],
        &[0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0],
    ] {
        let refused = Psbt::parse(&[b"psbt\xff", length].concat()).err();
        assert_eq!(refused, Some(Refusal::NonMinimalCompactSize));
    }
}

#[test]
fn refuses_counts_outside_the_limits() {
    let shape = |inputs: usize, outputs: usize| {
        let mut case = Case::new();
        case.inputs = (0..inputs).map(|i| ([1; 32], i as u32, vec![])).collect();
        case.outputs = vec![(1, shop()); outputs];
        case.maps = vec![vec![]; inputs + outputs];
        Psbt::parse(&case.file()).err()
    };
    assert_eq!(shape(64, 64), None);
    assert_eq!(shape(0, 1), Some(Refusal::NoInputs));
    assert_eq!(shape(65, 1), Some(Refusal::TooManyInputs));
    assert_eq!(shape(1, 65), Some(Refusal::TooManyOutputs));
    let script = refusal(|c| c.inputs[0].2 = vec![0x51]);
    assert_eq!(script, Some(Refusal::InputScriptNotEmpty));
}
