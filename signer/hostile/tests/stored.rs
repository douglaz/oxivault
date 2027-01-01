//! Every stored input once more, without a fuzzer: the smallest set that reaches as much as all of them, and
//! those that have shown a defect. A test for each target, so that they run beside each other.

use oxivault_signer_hostile::target;
use std::path::Path;

fn replay(name: &str) {
    let run = target(name).unwrap();
    let folder = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("corpus")
        .join(name);
    let mut count = 0;
    for file in std::fs::read_dir(folder).unwrap() {
        let path = file.unwrap().path();
        // Shown only if the test fails.
        println!("{}", path.display());
        run(&std::fs::read(path).unwrap());
        count += 1;
    }
    assert!(count > 0, "nothing is stored for {name}");
}

#[test]
fn card() {
    replay("card");
}
#[test]
fn codes() {
    replay("codes");
}
#[test]
fn curve() {
    replay("curve");
}
#[test]
fn payment() {
    replay("payment");
}
#[test]
fn picture() {
    replay("picture");
}
#[test]
fn program() {
    replay("program");
}
#[test]
fn updater() {
    replay("updater");
}

#[test]
fn shared() {
    replay("shared");
}
