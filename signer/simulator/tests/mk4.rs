mod common;

use common::{at, pages, psbt, shop, Card, To};
use oxivault_signer_core::descriptor_checksum;
use oxivault_signer_screen::WIDTH;
use oxivault_signer_simulator::{events, read_oled, Board, Seen, Simulator};

fn shot(done: &Simulator, name: &str) -> Seen {
    let (_, frame) = done.shots.iter().find(|(label, _)| label == name).unwrap();
    read_oled(|x, y| {
        let at = y * WIDTH + x;
        frame[at / 4] >> (6 - 2 * (at % 4)) & 3 != 0
    })
    .unwrap()
}

/// The published BIP-39 test words and TREZOR as phone-key sequences, which open the wallet.
fn unlock() -> String {
    let mut script = String::from("enter 2\n");
    for code in [
        "53425", "946637", "84265", "9327", "9283", "7287243", "96784", "873385", "53425",
        "946637", "84265", "935569",
    ] {
        script += &format!("type {code}\nenter\n");
        match code {
            "9327" => script += "type 888\n",
            "9283" => script += "type 8\n",
            _ => {}
        }
        script += "enter\n";
    }
    script += "type 0\n";
    for keys in ["29999888", "55", "29", "999998", "77555", "888"] {
        script += &format!("type {keys}\nenter\n");
    }
    script + "type 0\nenter\n"
}

#[test]
fn a_trailing_passphrase_space_is_visible_on_review() {
    let card = Card::new(&[]);
    let typing = unlock();
    let script = typing.strip_suffix("type 0\nenter\n").unwrap().to_owned()
        + "type 67777\nenter\ntype 0\nshot review\n";
    let done = Simulator::script_for(Board::Mk4, &card.0, events(&script, &card.0).unwrap());
    assert_eq!(shot(&done, "review").rows[0], "TREZOR␣");
}

#[test]
fn repeated_ok_does_not_approve_signers() {
    let body = include_str!("../../compare/data/shared-approval.txt")
        .lines()
        .nth(1)
        .unwrap();
    let sum = descriptor_checksum(body.as_bytes()).unwrap();
    let text = format!("{body}#{}", std::str::from_utf8(&sum).unwrap());
    let card = Card::new(&[("list.wallet", text.as_bytes())]);
    let mut script = unlock();
    script += "down 6\nenter 3\nenter 10\nshot question\n\
               enter 30\nshot stayed\ntype 3\nshot approved\n";
    let done = Simulator::script_for(Board::Mk4, &card.0, events(&script, &card.0).unwrap());
    let question = shot(&done, "question");
    assert_eq!(question.title, "Approve shared wallet");
    assert!(question.keys.starts_with("5/5 "));
    assert!(question.keys.ends_with("3 approve"));
    assert_eq!(shot(&done, "stayed"), question);
    assert_eq!(shot(&done, "approved").title, "Shared wallet 2 of 3");
}

#[test]
fn leaving_the_dice_asks_before_discarding_throws() {
    let card = Card::new(&[]);
    let script = "enter\ndown\nenter 2\ntype 123456\nshot throws\ntype 0\nshot question\n\
                  enter\nshot kept\ntype 0\ndown\nenter\nshot discarded\n";
    let done = Simulator::script_for(Board::Mk4, &card.0, events(script, &card.0).unwrap());
    assert_eq!(shot(&done, "question").title, "Discard this entry?");
    let throws = shot(&done, "throws");
    assert_eq!(throws.rows[3], "123456");
    assert_eq!(shot(&done, "kept"), throws);
    assert_eq!(shot(&done, "discarded").rows[0], "Type the words");
}

#[test]
fn a_payment_of_more_than_a_thousand_pages_is_read_and_signed() {
    let data = To::Script([&[0x6a][..], &[0xa5; 60_000]].concat());
    let file = psbt(
        &[(at(false, 0), 100_000_000)],
        &[(90_000_000, shop()), (0, data)],
    );
    let count = pages(&file).len();
    assert!(count > 1000);
    let card = Card::new(&[("long.psbt", &file)]);
    let script = unlock()
        + &format!(
            "enter 2\nshot first\nenter {}\nshot last\ntype 3\nshot signed\n",
            count - 1
        );
    let done = Simulator::script_for(Board::Mk4, &card.0, events(&script, &card.0).unwrap());
    assert!(shot(&done, "first")
        .keys
        .starts_with(&format!("1/{count} ")));
    let last = shot(&done, "last");
    assert!(last.keys.starts_with(&format!("{count}/{count} ")));
    assert!(last.keys.ends_with("3 sign"));
    assert!(shot(&done, "signed").title.starts_with("Signed"));
}
