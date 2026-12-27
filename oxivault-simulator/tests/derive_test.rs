//! `derive` works with the phrase of the user, and with no other.

use std::io::Write;
use std::process::{Command, Output, Stdio};

fn derive(input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_oxivault-sim"))
        .args(["derive", "--count", "1"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

const TWELVE: &str = "legal winner thank year wave sausage worth useful legal winner thank yellow";

#[test]
fn without_one_whole_phrase_there_is_no_address() {
    let two_lines = format!("{TWELVE}\n{TWELVE}\n");
    for input in ["", "\n", "  \n", &two_lines] {
        let output = derive(input);
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn the_phrase_comes_from_the_input() {
    let output = derive(&format!("{TWELVE}\n"));
    assert!(output.status.success());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("Phrase: 12 words"));
    // Calculated with another program.
    assert!(text.contains("m/84'/0'/0'/0/0: bc1qgkju4yvvtuz0s8vqn837q396jezu2h8ex7gk98"));
}
