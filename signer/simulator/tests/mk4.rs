mod common;

use common::Card;
use oxivault_signer_core::{descriptor_checksum, Model};
use oxivault_signer_screen::WIDTH;
use oxivault_signer_simulator::{events, read_oled, Seen, Simulator};

fn shot(done: &Simulator, name: &str) -> Seen {
    let (_, frame) = done.shots.iter().find(|(label, _)| label == name).unwrap();
    read_oled(|x, y| {
        let at = y * WIDTH + x;
        frame[at / 4] >> (6 - 2 * (at % 4)) & 3 != 0
    })
    .unwrap()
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
    let mut script = String::from("enter 2\n");
    // The published BIP-39 test words and TREZOR as phone-key sequences.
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
    script += "type 0\nenter\ndown 6\nenter 3\nenter 10\nshot question\n\
               enter 30\nshot stayed\ntype 3\nshot approved\n";
    let done = Simulator::script_for(Model::Mk4, &card.0, events(&script, &card.0).unwrap());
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
    let done = Simulator::script_for(Model::Mk4, &card.0, events(script, &card.0).unwrap());
    assert_eq!(shot(&done, "question").title, "Discard this entry?");
    let throws = shot(&done, "throws");
    assert_eq!(throws.rows[3], "123456");
    assert_eq!(shot(&done, "kept"), throws);
    assert_eq!(shot(&done, "discarded").rows[0], "Type the words");
}
