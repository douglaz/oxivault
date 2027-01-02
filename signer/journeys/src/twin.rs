//! The device beside the simulator. Both get the same steps and the same card. Whenever the simulator
//! waits for the next step, the device must show the same picture, and in the end the same files must be
//! on both cards.

use crate::bench::{Bench, MS, SETTLED};
use crate::common::scenes::Scene;
use crate::common::{Card, UNLOCK};
use oxivault_signer_core::Model;
use oxivault_signer_screen::{oled, Event, Press, WIDTH};
use oxivault_signer_simulator::{
    events, oled_png, png, read, read_oled, Board, Seen, Simulator, Step,
};
use rsemu_dev_stm32::watch;
use std::time::Instant;

/// The longest work between a key and the next page, in seconds of the device.
const PATIENCE: u64 = 60;

/// Plays a scene from the wallet of the test words on, or from the first page if the scene does. Gives the
/// simulator's end of it, with its card.
pub fn play(b: &mut Bench, name: &str, scene: &Scene) -> (Card, Simulator) {
    let card = Card::of(scene);
    let (before, steps) = script(&card, scene, b.model);
    let board = match b.model {
        Model::Q => Board::Q,
        Model::Mk4 => Board::Mk4,
    };
    let done = Simulator::script_for(board, &card.0, steps.clone());
    // The simulator asks once more behind the last step.
    assert_eq!(done.waited.len(), steps.len() + 1, "it ended early");
    let files: Vec<_> = scene.files.iter().map(|(n, f)| (&n[..], &f[..])).collect();
    b.card(0, &files);

    let outside = || watch::MEMORY.lock().words;
    let used = outside();
    let mut seen = vec![false; done.frames.len()];
    let began = (Instant::now(), b.d.now_ns());
    let mut tick_at = began.1;
    let mut at = done.waited[before] - 1;
    for (i, &waited) in done.waited.iter().enumerate().skip(before) {
        let goal = waited - 1;
        let shot = match steps.get(i) {
            Some(Step::Shot(name)) => Some(&name[..]),
            _ => None,
        };
        until(b, name, &done.frames, at..=goal, &mut seen, shot);
        if let Some(step) = steps.get(i) {
            take(b, step, done.waited[i + 1] > waited, &mut tick_at);
        }
        at = goal;
    }
    b.picture(name);
    let first = done.waited[before] - 1;
    let missed: Vec<usize> = (first..seen.len()).filter(|&i| !seen[i]).collect();
    let title = |i: &usize| {
        seen_page(b.model, &done.frames[*i]).map(|s| format!("{} {:?}", s.title, s.rows[0]))
    };
    println!(
        "{name}: {} pages like the simulator's, {} went by unseen: {:?}; {} ms, here {} ms",
        seen.len() - first - missed.len(),
        missed.len(),
        missed.iter().filter_map(title).collect::<Vec<_>>(),
        (b.d.now_ns() - began.1) / MS,
        began.0.elapsed().as_millis()
    );
    assert_eq!(outside(), used, "{name}: the outer memory is used");
    same_card(b, &card);
    (card, done)
}

/// How many steps the simulator needs before the scene begins, and all steps.
fn script(card: &Card, scene: &Scene, model: Model) -> (usize, Vec<Step>) {
    let mk4;
    let unlock = match (scene.locked, model) {
        (true, _) => "",
        (false, Model::Q) => UNLOCK,
        (false, Model::Mk4) => {
            mk4 = crate::mk4::unlock_steps() + "type 0\nenter\n";
            &mk4
        }
    };
    let steps = |text: &str| events(text, &card.0).expect("a script");
    let all = steps(&format!("{unlock}{}", scene.script));
    (steps(unlock).len(), all)
}

/// The scene in the simulator alone.
pub fn simulated(card: &Card, scene: &Scene) -> Simulator {
    Simulator::script(&card.0, script(card, scene, Model::Q).1)
}

/// Runs until the last of these frames is on the display, and takes a picture of it if it has a name.
/// Those before it may go by.
fn until(
    b: &mut Bench,
    name: &str,
    frames: &[Vec<u8>],
    mut range: std::ops::RangeInclusive<usize>,
    seen: &mut [bool],
    shot: Option<&str>,
) {
    let goal = *range.end();
    let limit = b.d.now_ns() + PATIENCE * 1000 * MS;
    let mut last = None;
    loop {
        let generation = b.d.frame().generation;
        if last != Some(generation) {
            last = Some(generation);
            if let Some(now) = b.frame() {
                let place = range
                    .clone()
                    .find(|&i| same_frame(b.model, &now, &frames[i]));
                if let Some(place) = place {
                    seen[place] = true;
                    range = place..=goal;
                }
                if same_frame(b.model, &now, &frames[goal]) {
                    seen[goal] = true;
                    if matches!(b.model, Model::Mk4) && now.iter().any(|&byte| byte != 0) {
                        let expected = seen_page(b.model, &frames[goal])
                            .unwrap_or_else(|| panic!("{name}: page {goal} cannot be read back"));
                        assert_eq!(b.ours().as_ref(), Some(&expected));
                    }
                    if let Some(shot) = shot {
                        b.picture(shot);
                    }
                    return b.settle();
                }
            }
        }
        if b.d.now_ns() > limit {
            b.picture("stuck");
            let picture = match b.model {
                Model::Q => png,
                Model::Mk4 => oled_png,
            };
            b.keep("expected.png", &picture(&frames[goal]));
            panic!(
                "{name}: page {goal} does not come: {:?}\nbut {:?}\n{}",
                seen_page(b.model, &frames[goal]),
                b.ours(),
                b.d.wallet().diag()
            );
        }
        b.run(20);
    }
}

/// Does on the device what the script does.
fn take(b: &mut Bench, step: &Step, moves: bool, tick_at: &mut u64) {
    match step {
        Step::Do(Event::Key(press)) => {
            *tick_at = b.d.now_ns();
            match press {
                Press::Letter(letter) if matches!(b.model, Model::Mk4) => {
                    b.keys(&(*letter as char).to_string())
                }
                Press::Letter(letter) => b.text_keys(&(*letter as char).to_string()),
                Press::Enter => b.press("enter"),
                Press::Delete => b.press("delete"),
                Press::Cancel => b.press("cancel"),
                Press::Up => b.press("up"),
                Press::Down => b.press("down"),
                Press::Left => b.press("left"),
                Press::Right => b.press("right"),
            }
        }
        Step::Do(Event::Tick) => {
            *tick_at += 250 * MS;
            // Drawing and scanner setup use time on the board. Leave room for the next frame check.
            let ms = tick_at.saturating_sub(b.d.now_ns() + SETTLED * MS) / MS;
            if !moves && ms > 0 {
                b.run(ms);
            }
        }
        Step::Do(Event::Repeat(_)) => {} // The Coldcard keyboards report only new presses.
        // Bytes that are no letters, as when the line is disturbed.
        Step::Do(Event::Unreadable) => b.scanner().say(b"B$ZP\xff\x00\x80\r\n"),
        Step::Do(Event::Scanned | Event::ScannerMissing) => {
            unreachable!("a script has the text, or mutes the scanner")
        }
        Step::Scan(text) => b.scanner().show(text),
        Step::Mute(mute) => b.scanner().mute(*mute),
        Step::Shot(_) => {}
    }
}

fn same_frame(model: Model, actual: &[u8], expected: &[u8]) -> bool {
    match model {
        Model::Q => actual == expected,
        Model::Mk4 => {
            actual.len() == oled::WIDTH * oled::HEIGHT / 4
                && actual
                    .as_chunks::<{ oled::WIDTH / 4 }>()
                    .0
                    .iter()
                    .zip(expected.as_chunks::<{ WIDTH / 4 }>().0)
                    .all(|(actual, expected)| actual == &expected[..oled::WIDTH / 4])
        }
    }
}

pub fn seen_page(model: Model, frame: &[u8]) -> Option<Seen> {
    match model {
        Model::Q => read(frame),
        Model::Mk4 => read_oled(|x, y| {
            let at = y * WIDTH + x;
            frame[at / 4] >> (6 - 2 * (at % 4)) & 3 != 0
        }),
    }
}

/// Every file on one card is on the other, with the same bytes.
fn same_card(b: &Bench, card: &Card) {
    let mut names = vec![];
    for entry in std::fs::read_dir(&card.0).expect("the simulator's card") {
        let name = entry.expect("a file").file_name();
        let name = name.into_string().expect("a name");
        assert!(b.saved(&name) == card.read(&name), "{name} is another file");
        names.push(name);
    }
    names.sort();
    assert_eq!(b.names(), names, "other files on the card");
    println!("the same {} files on both cards", names.len());
}
