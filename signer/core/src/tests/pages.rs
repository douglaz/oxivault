use super::*;
use std::string::{String, ToString};

fn string(text: Text) -> String {
    String::from_utf8(text.as_bytes().to_vec()).unwrap()
}

/// The title and the rows of a page, without the empty ones at the end.
fn read(page: Page) -> (String, Vec<String>) {
    let mut rows: Vec<String> = page.rows.into_iter().map(string).collect();
    while rows.last().is_some_and(String::is_empty) {
        rows.pop();
    }
    assert!(rows
        .iter()
        .all(|row| !row.is_empty() && row.len() <= COLUMNS));
    let title = string(page.title);
    assert!(title.len() <= TITLE_COLUMNS);
    (title, rows)
}

fn press(session: Session<'_>, key: Key) -> Session<'_> {
    match session.press(key) {
        Answer::Reading(session) => session,
        _ => panic!("the session has ended"),
    }
}

/// All pages, by going through them.
fn pages(case: &Case) -> Vec<(String, Vec<String>)> {
    case.check(|review| {
        let mut session = Session::new(review.ok().unwrap()).ok().unwrap();
        let mut all = vec![];
        for i in 0..session.page_count() {
            assert_eq!(session.position(), i);
            all.push(read(session.page().ok().unwrap()));
            session = press(session, Key::Next);
        }
        assert_eq!(session.position() + 1, session.page_count());
        all
    })
}

fn titles(case: &Case) -> Vec<String> {
    pages(case).into_iter().map(|page| page.0).collect()
}

/// Two inputs with these sequence numbers, and a lock height beside them.
#[test]
fn a_delay_in_blocks_has_a_page() {
    let case = Case::new();
    let time = Err(Refusal::RelativeLock);
    for (first, second, answer) in [
        (1, 0, Ok(Some("1"))),
        (0xffff, 2, Ok(Some("65535"))),
        (2, 9, Ok(Some("9"))),
        // Bits that BIP-68 gives no meaning.
        (0x7fbf_0003, 0, Ok(Some("3"))),
        // Bit 31, and a length of zero.
        (0x8000_0001, 0x8040_ffff, Ok(None)),
        (0, 0x0040_0000, Ok(None)),
        (0x0040_0001, 0, time),
        (5, 0x0040_ffff, time),
    ] {
        let mut file = case.file();
        // The transaction is the first value of the file. Each input has 41 bytes and ends with its sequence.
        for (at, sequence) in [(8 + 42, first), (8 + 83, second)] {
            assert_eq!(file[at..at + 4], 0xffff_fffdu32.to_le_bytes());
            file[at..at + 4].copy_from_slice(&u32::to_le_bytes(sequence));
        }
        let review = Review::check(Psbt::parse(&file).unwrap(), case.wallet());
        let blocks = match (review, answer) {
            (Ok(review), Ok(blocks)) => {
                let pages =
                    (0..review.page_count().unwrap()).map(|n| read(review.page(n).unwrap()));
                let pages: Vec<_> = pages.skip(3).collect();
                assert_eq!(pages[0].0, "Block height");
                assert_eq!(pages.last().unwrap().0, "Sign this transaction?");
                (blocks, pages[1..pages.len() - 1].to_vec())
            }
            (review, answer) => {
                assert_eq!(review.err(), answer.err());
                continue;
            }
        };
        let rows = |blocks: &str| {
            [
                "This payment may wait",
                "until one coin has",
                blocks,
                "confirmations.",
                "If it has not arrived",
                "do not pay again.",
            ]
            .map(String::from)
            .to_vec()
        };
        let page = blocks.0.map(|n| ("Age of the coins".to_string(), rows(n)));
        assert_eq!(blocks.1, Vec::from_iter(page));
    }
}

#[test]
fn writes_amounts_with_every_digit() {
    for (satoshis, text) in [
        (0, "0.00000000 BTC"),
        (1, "0.00000001 BTC"),
        (99_999_999, "0.99999999 BTC"),
        (100_000_000, "1.00000000 BTC"),
        (123_456_789, "1.23456789 BTC"),
        (1_000_000_010, "10.00000010 BTC"),
        (MAX_MONEY, "21000000.00000000 BTC"),
        (u64::MAX, "184467440737.09551615 BTC"),
    ] {
        assert_eq!(string(amount_text(satoshis)), text);
    }
}

#[test]
fn writes_paths() {
    let at = |taproot, account, change, index| {
        string(path_text(KeyPath {
            taproot,
            account,
            change,
            index,
        }))
    };
    assert_eq!(at(false, 0, false, 0), "m/84h/1h/0h/0/0");
    assert_eq!(at(false, 7, true, 102), "m/84h/1h/7h/1/102");
    let last = HARDENED - 1;
    assert_eq!(at(true, 7, true, 102), "m/86h/1h/7h/1/102");
    assert_eq!(
        at(false, last, true, last),
        "m/84h/1h/2147483647h/1/2147483647"
    );
}

#[test]
fn the_pages_of_a_payment() {
    let page = |title: &str, rows: &[&str]| {
        let rows = rows.iter().map(|row| row.to_string()).collect();
        (title.to_string(), rows)
    };
    let expected = [
        page(
            "Output 1 of 2: payment",
            &[
                "0.00070000 BTC",
                "tb1q hwam hwam hwam",
                "hwam hwam hwam hwam",
                "hwam nuf3 3s",
            ],
        ),
        page(
            "Output 2 of 2: change",
            &["0.00039000 BTC", "comes back to you at", "m/84h/1h/0h/1/14"],
        ),
        page(
            "Totals",
            &[
                "To others",
                "0.00070000 BTC",
                "To you besides change",
                "0.00000000 BTC",
                "Fee",
                "0.00001000 BTC",
            ],
        ),
        page(
            "Block height",
            &[
                "The network accepts",
                "this payment only",
                "after block",
                "800000",
                "If it has not arrived",
                "do not pay again.",
            ],
        ),
        page(
            "Sign this transaction?",
            &["You have now seen all", "there is to see."],
        ),
    ];
    assert_eq!(pages(&Case::new()), expected);
}

/// A row more than a page can hold goes to the next page, with the same title.
#[test]
fn long_outputs_go_on_to_the_next_page() {
    let mut case = Case::new();
    let data: Vec<u8> = (0..75).collect();
    case.outputs[0] = (5, [&[0x6a, 75][..], &data].concat());
    let all = pages(&case);
    let rows: Vec<String> = all
        .iter()
        .take_while(|page| page.0 == "Output 1 of 2: data")
        .flat_map(|page| page.1.clone())
        .collect();
    assert_eq!(rows.len(), 2 + 10);
    assert_eq!(all[2].0, "Output 2 of 2: change");
    assert_eq!(
        rows[..3],
        [
            "0.00000005 BTC",
            "is lost, with data",
            "4b00 0102 0304 0506"
        ]
    );
    let digits: String = rows[2..].concat().replace(' ', "");
    assert_eq!(hex(&digits), case.outputs[0].1[1..]);
}

#[test]
fn shows_64_outputs_and_the_longest_addresses() {
    let mut case = Case::new();
    let taproot = |n: u8| [&[0x51, 32][..], &[n; 32]].concat();
    case.outputs = (0..64).map(|n| (1_000 + n as u64, taproot(n))).collect();
    case.maps.truncate(2);
    case.maps.extend(vec![vec![]; 64]);
    let all = pages(&case);
    for (n, (title, rows)) in all[..64].iter().enumerate() {
        assert_eq!(*title, std::format!("Output {} of 64: payment", n + 1));
        assert_eq!(rows[0], std::format!("0.0000{} BTC", 1_000 + n));
        let shown = rows[1..].concat().replace(' ', "");
        let address = string(address(&taproot(n as u8)).ok().unwrap());
        assert_eq!((address.len(), shown), (62, address));
    }
    assert_eq!(all[64].0, "Totals");
}

#[test]
fn warns_about_a_high_fee() {
    // 110,000 come in. A fee of exactly 5 % is not high, one satoshi less for the shop makes it so.
    let paying = |shop: u64, change: u64| {
        let mut case = Case::new();
        case.outputs[0].0 = shop;
        case.outputs[1].0 = change;
        titles(&case).contains(&"Warning: high fee".to_string())
    };
    assert!(!paying(100_000, 5_000));
    assert!(paying(99_999, 5_000));
    // The change does not count as paid.
    assert!(paying(10_000, 99_000));
}

#[test]
fn warns_about_our_own_addresses_and_files_without_a_payment() {
    let warnings = |change: fn(&mut Case)| -> Vec<String> {
        let mut case = Case::new();
        change(&mut case);
        let titles = titles(&case).into_iter();
        titles.filter(|t| t.starts_with("Warning")).collect()
    };
    assert!(warnings(|_| ()).is_empty());
    // The second output goes to a receiving address.
    let own_address = warnings(|c| {
        c.outputs[1].1 = own(5);
        c.maps[3] = vec![claim(2, 5)];
    });
    assert_eq!(own_address, ["Warning: not change"]);
    let mut case = Case::new();
    case.outputs[1].1 = own(5);
    case.maps[3] = vec![claim(2, 5)];
    let own_address = &pages(&case)[1];
    assert_eq!(own_address.0, "Output 2 of 2: yourself");
    assert_eq!(own_address.1[4], "m/84h/1h/0h/0/5");
    let nobody_else = warnings(|c| {
        c.outputs.remove(0);
        c.outputs[0].0 = 109_000;
        c.maps.remove(2);
    });
    assert_eq!(nobody_else, ["Warning: high fee", "Warning: no payment"]);
}

#[test]
fn approving_needs_the_last_page() {
    Case::new().check(|review| {
        let mut session = Session::new(review.ok().unwrap()).ok().unwrap();
        for i in 0..4 {
            session = press(session, Key::Approve);
            assert_eq!(session.position(), i);
            session = press(session, Key::Next);
        }
        // Back and forth. The first page has none before it.
        for position in [3, 2, 1, 0, 0] {
            session = press(session, Key::Back);
            assert_eq!(session.position(), position);
            session = press(session, Key::Approve);
        }
        for _ in 0..4 {
            session = press(session, Key::Next);
        }
        assert!(matches!(session.press(Key::Approve), Answer::Approved(_)));
    });
}

#[test]
fn cancels_on_every_page() {
    for page in 0..5 {
        Case::new().check(|review| {
            let mut session = Session::new(review.ok().unwrap()).ok().unwrap();
            for _ in 0..page {
                session = press(session, Key::Next);
            }
            assert!(matches!(session.press(Key::Cancel), Answer::Cancelled));
        });
    }
}

#[test]
fn a_new_file_starts_at_its_first_page() {
    let mut other = Case::new();
    other.outputs[0].0 = 69_000;
    Case::new().check(|review| {
        let mut session = Session::new(review.ok().unwrap()).ok().unwrap();
        for _ in 0..4 {
            session = press(session, Key::Next);
        }
        other.check(|review| {
            let session = session.load(review.ok().unwrap()).ok().unwrap();
            assert_eq!(session.position(), 0);
            let (_, rows) = read(session.page().ok().unwrap());
            assert_eq!(rows[0], "0.00069000 BTC");
            assert!(matches!(session.press(Key::Approve), Answer::Reading(_)));
        });
    });
}

#[test]
fn fee_compares_only_with_addresses_paid() {
    let mut case = Case::new();
    case.outputs = vec![(1_000, shop()), (50_000, own(5)), (54_000, vec![0x6a])];
    case.maps[3] = vec![claim(2, 5)];
    case.maps.push(vec![]);
    let paid = |c: &Case| {
        pages(c)
            .into_iter()
            .find(|(title, _)| title == "Warning: high fee")
            .map(|(_, rows)| rows[5].clone())
    };
    assert_eq!(paid(&case).as_deref(), Some("0.00001000 BTC"));
    case.outputs[0].0 = 0;
    assert_eq!(paid(&case).as_deref(), Some("0.00000000 BTC"));
    case.outputs.remove(0);
    case.maps.remove(2);
    assert_eq!(paid(&case).as_deref(), Some("0.00050000 BTC"));
    case.outputs[1].0 = 57_500;
    assert_eq!(paid(&case), None);
}
