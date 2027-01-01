//! Damaged and hostile input for the signer. Each module has one way into it: `run` takes the bytes of a
//! fuzzer, builds an input from them, gives it to the signer and panics if the answer breaks a rule.
//!
//! `../scripts/hostile.sh` fuzzes them. `cargo test` replays what is stored in `corpus`, without a fuzzer.
//! `../docs/hostile-input-report.md` says what was found and what nothing here reaches.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

pub mod card;
pub mod codes;
pub mod curve;
pub mod disk;
pub mod input;
mod look;
pub mod payment;
pub mod picture;
pub mod program;
pub mod shared;
pub mod updater;
pub mod wallet;

#[path = "../../simulator/src/oled.rs"]
mod oled;
#[path = "../../simulator/src/reader.rs"]
mod reader;
use reader::Seen;

/// The colour of each pixel of a frame, as the reader wants it.
fn pixels(frame: &[u8]) -> Vec<u8> {
    let four = |byte: &u8| [6, 4, 2, 0].map(|shift| byte >> shift & 3);
    frame.iter().flat_map(four).collect()
}

/// What a frame of the Q says. Most frames come again and again, and reading one takes long.
fn seen(frame: &[u8]) -> Rc<Seen> {
    thread_local!(static KNOWN: RefCell<HashMap<Vec<u8>, Rc<Seen>>> = RefCell::default());
    KNOWN.with_borrow_mut(|known| {
        if let Some(seen) = known.get(frame) {
            return seen.clone();
        }
        if known.len() == 2000 {
            known.clear();
        }
        let seen = Rc::new(reader::read(frame).expect("text in its place"));
        known.insert(frame.to_vec(), seen.clone());
        seen
    })
}

/// What takes the bytes for one target.
pub type Run = fn(&[u8]);

pub const TARGETS: [(&str, Run); 8] = [
    ("card", card::run),
    ("codes", codes::run),
    ("curve", curve::run),
    ("payment", payment::run),
    ("picture", picture::run),
    ("program", program::run),
    ("shared", shared::run),
    ("updater", updater::run),
];

pub fn target(name: &str) -> Option<Run> {
    let found = TARGETS.iter().find(|(target, _)| *target == name);
    found.map(|(_, run)| *run)
}
