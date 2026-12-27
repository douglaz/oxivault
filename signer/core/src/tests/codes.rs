use super::*;
use std::boxed::Box;
use std::format;

fn file(length: usize) -> Vec<u8> {
    (0..length).map(|i| (i * i % 251) as u8).collect()
}

fn split(file: &[u8], letters: usize) -> Vec<Vec<u8>> {
    let Ok(splitter) = Splitter::new(file, letters) else {
        panic!("not split");
    };
    let part = |i| {
        let mut out = [0; 4296];
        let length = splitter.part(i, &mut out).unwrap();
        assert!(length <= letters);
        out[..length].to_vec()
    };
    (0..splitter.total()).map(part).collect()
}

fn joiner() -> Box<Joiner> {
    Box::new(Joiner::new())
}

#[test]
fn writes_what_the_specification_says() {
    // "foobar" is the test vector of RFC 4648 section 10. Five bytes go into the first part.
    let parts = split(b"foobar", 16);
    assert_eq!(
        parts,
        [b"B$2P0200MZXW6YTB".to_vec(), b"B$2P0201OI".to_vec()]
    );
    let short = Splitter::new(b"{}", 16).ok().unwrap();
    let mut out = [0; 12];
    assert_eq!(short.part(0, &mut out), Ok(12));
    assert_eq!(&out, b"B$2P0100PN6Q");
    assert_eq!(short.part(1, &mut out), Err(Refusal::OutOfRange));
    assert_eq!(short.part(0, &mut [0; 11]), Err(Refusal::OutputTooSmall));
    assert!(Splitter::new(b"", 100).is_err());
    assert!(Splitter::new(b"a", 15).is_err());
    assert!(Splitter::new(b"a", 4297).is_err());
    // The parts are about as large, and two digits count them.
    let lengths = |n, letters| {
        split(&file(n), letters)
            .iter()
            .map(Vec::len)
            .collect::<Vec<_>>()
    };
    assert_eq!(lengths(101, 88), [64, 64, 58]);
    assert_eq!(split(&file(1295 * 5), 16)[1294][..8], *b"B$2PZZZY");
    assert!(Splitter::new(&file(1295 * 5 + 1), 16).is_err());
}

#[test]
fn joins_parts_in_any_order() {
    let mut joiner = joiner();
    for length in [1, 4, 5, 6, 99, 100, 101, 5000] {
        let file = file(length);
        let parts = split(&file, 88);
        let n = parts.len();
        // Forwards, backwards, and the last one first or in the middle. Each comes twice.
        let orders: [&dyn Fn(usize) -> usize; 4] =
            [&|i| i, &|i| n - 1 - i, &|i| (i + n - 1) % n, &|i| {
                (i + n / 2) % n
            }];
        for order in orders {
            joiner.clear();
            assert_eq!((joiner.total(), joiner.missing()), (0, 0));
            assert!(joiner.joined().is_none());
            for i in 0..n {
                assert!(joiner.joined().is_none());
                assert_eq!(joiner.add(&parts[order(i)]), Ok(()));
                assert_eq!(joiner.add(&parts[order(i)]), Ok(()));
                assert_eq!((joiner.total(), joiner.missing()), (n, n - 1 - i));
            }
            assert_eq!(joiner.joined(), Some(&file[..]));
            assert!(!joiner.is_compressed());
        }
    }
}

#[test]
fn reads_all_encodings() {
    let mut joiner = joiner();
    for text in ["B$HP0201FF", "B$HP020000A1"] {
        assert_eq!(joiner.add(text.as_bytes()), Ok(()));
    }
    assert_eq!(joiner.joined(), Some(&[0, 0xa1, 0xff][..]));
    joiner.clear();
    assert_eq!(joiner.add(b"B$ZP0100MZXW6YTBOI"), Ok(()));
    assert!(joiner.is_compressed());
    assert_eq!(joiner.joined(), Some(&b"foobar"[..]));
}

#[test]
fn refuses_parts_that_do_not_belong_together() {
    let mut joiner = joiner();
    let mut add = |texts: &[&str]| {
        joiner.clear();
        let (last, first) = texts.split_last().unwrap();
        for text in first {
            assert_eq!(joiner.add(text.as_bytes()), Ok(()));
        }
        let before = joiner.missing();
        let answer = joiner.add(last.as_bytes());
        // What is refused changes nothing.
        assert!(answer.is_ok() || joiner.missing() == before);
        answer
    };
    let other = Err(Refusal::CodeOfOtherFile);
    // Another number of parts, another encoding.
    assert_eq!(add(&["B$HP0300AA", "B$HP0401BB"]), other);
    assert_eq!(add(&["B$HP0300AA", "B$2P0301GE"]), other);
    assert_eq!(add(&["B$2P0300GE", "B$ZP0301GE"]), other);
    // Other bytes at the same place, or more of them.
    assert_eq!(add(&["B$HP0300AABB", "B$HP0300AABC"]), other);
    assert_eq!(add(&["B$HP0302AABB", "B$HP0302AABC"]), other);
    assert_eq!(add(&["B$HP0302AABB", "B$HP0302AA"]), other);
    assert_eq!(add(&["B$HP0302AA", "B$HP0302AABB"]), other);
    // Only the last part may be shorter.
    assert_eq!(add(&["B$HP0300AABB", "B$HP0301AA"]), other);
    assert_eq!(add(&["B$HP0300AABB", "B$HP0301AABBCC"]), other);
    assert_eq!(add(&["B$HP0300AABB", "B$HP0302AABBCC"]), other);
    assert_eq!(add(&["B$HP0302AABBCC", "B$HP0300AABB"]), other);
    assert_eq!(add(&["B$HP0302AABB", "B$HP0300AABB"]), Ok(()));
}

#[test]
fn refuses_what_is_no_part() {
    let mut joiner = joiner();
    let mut add = |text: &str| joiner.add(text.as_bytes());
    let headers = [
        "",
        "B$HP010",
        "A$HP0100AA",
        "B%HP0100AA",
        "B$hP0100AA",
        "B$3P0100AA",
        "B$HP0000AA",
        "B$HP0101AA",
        "B$HP0a00AA",
        "B$HP010/AA",
        "B$HP01/0AA",
        "bitcoin:tb1qw508d6",
    ];
    for text in headers {
        assert_eq!(add(text), Err(Refusal::NotBbqr), "{text}");
    }
    assert_eq!(add("B$HT0100AA"), Err(Refusal::CodeNotPsbt));
    let damaged = [
        "B$HP0100",
        "B$HP0100A",
        "B$HP0100AAA",
        "B$HP0100AG",
        "B$HP0100aa",
        "B$HP0100A/",
        "B$2P0100A",
        "B$2P0100AAA",
        "B$2P0100AAAAAA",
        "B$2P0100GF",
        "B$2P0100G1",
        "B$2P01008A",
        "B$2P0100ge",
        "B$2P0100GE======",
    ];
    for text in damaged {
        assert_eq!(add(text), Err(Refusal::CodeDamaged), "{text}");
    }
    assert_eq!(
        add(&format!("B$HP0100{}", "A".repeat(4298))),
        Err(Refusal::CodeDamaged)
    );
    assert_eq!(joiner.total(), 0);
}

#[test]
fn stays_within_its_memory() {
    let mut joiner = joiner();
    let part = |size: usize| format!("B$HP3K00{}", "AB".repeat(size));
    // 128 parts.
    let most = MAX_JOINED / 128;
    assert_eq!(
        joiner.add(part(most + 1).as_bytes()),
        Err(Refusal::CodesTooLarge)
    );
    assert_eq!(
        joiner.add(format!("B$HP3K3J{}", "CD".repeat(most)).as_bytes()),
        Ok(())
    );
    assert_eq!(joiner.add(part(most).as_bytes()), Ok(()));
    assert_eq!(joiner.missing(), 126);
}
