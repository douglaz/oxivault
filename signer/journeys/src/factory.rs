//! From the soldering line to a unit with a PIN, as the official firmware leads there. After wltemu's
//! `scenarios/coldcard-q1/factory.inc` and `pin.inc`.
//!
//! This takes long, so the state of the unit is kept after each part, and a second run goes on from
//! the last one that is there.

use crate::bench::Bench;
use oxivault_signer_core::Model;
use std::path::Path;

/// A part of the road, and the name of its state.
type Part = (&'static str, fn(&mut Bench));

const PARTS: [Part; 6] = [
    ("1-battery", battery),
    ("2-lights", lights),
    ("3-keyboard", keyboard),
    ("4-cards", cards),
    ("5-bagged", bag),
    ("6-pin", pin),
];
/// The PIN of all journeys.
pub const PIN: [&str; 2] = ["12", "3456"];

pub fn road(b: &mut Bench, states: &Path) {
    if matches!(b.model, Model::Mk4) {
        return mk4(b, states);
    }
    let file = |name: &str| states.join(format!("{name}.state"));
    let done = PARTS.iter().rposition(|(name, _)| file(name).exists());
    if let Some(last) = done {
        b.load(&file(PARTS[last].0));
    }
    for (name, part) in &PARTS[done.map_or(0, |last| last + 1)..] {
        part(b);
        b.picture(name);
        b.save(&file(name));
    }
}

fn battery(b: &mut Bench) {
    b.blank_card(0);
    b.wait("Battery Test", 90);
    b.d.wallet_mut()
        .external_power(false)
        .expect("the plug out");
    b.wait_gone("Battery Test", 20);
    b.run(1000);
}

/// The three colours, the second display chip, and the light and the antenna for NFC.
fn lights(b: &mut Bench) {
    for _ in 0..3 {
        b.press("enter");
        b.run(1500);
    }
    b.wait("GPU Test okay?", 30);
    b.run(500);
    b.press("enter");
    b.wait("NFC light green?", 30);
    b.run(500);
    b.press("enter");
    b.wait("Tap phone to screen", 30);
    b.run(500);
    b.d.wallet_mut().nfc_tap().expect("a phone at the screen");
    b.wait("Keyboard Test", 30);
}

/// It asks for some keys, in an order of its own, and ignores the others.
fn keyboard(b: &mut Bench) {
    let letters = "1234567890qwertyuiopasdfghjkl'zxcvbnm,./"
        .chars()
        .map(String::from);
    let others = [
        "space", "nfc", "tab", "qr", "left", "up", "down", "right", "enter", "lamp", "shift",
        "symbol", "delete",
    ];
    let keys: Vec<String> = letters.chain(others.map(String::from)).collect();
    for _ in 0..8 {
        for key in &keys {
            b.press(key);
            b.run(300);
            if !b.says("Keyboard Test") {
                return;
            }
        }
    }
    panic!("the keyboard test does not end");
}

/// More lights, then both slots: a card out, in, and out.
fn cards(b: &mut Bench) {
    b.d.wallet_mut().external_power(true).expect("the plug in");
    for _ in 0..12 {
        b.run(1500);
        if b.says("Card A") {
            break;
        }
        b.picture("light");
        b.press("enter");
    }
    for (slot, name) in [(0, "Card A"), (1, "Card B")] {
        b.wait(name, 30);
        // The upper slot has had a card from the start.
        let mut inside = slot == 0;
        while b.says(name) {
            let out = b.says("Remove");
            if out && inside {
                b.d.wallet_mut().eject_card(slot).expect("the card out");
            } else if !out && !inside {
                b.blank_card(slot);
            }
            inside = !out;
            b.run(1500);
        }
    }
    b.run(1000);
}

fn bag(b: &mut Bench) {
    b.press("enter");
    b.wait("Bag Me Now", 30);
    b.run(500);
    b.press("enter");
    b.wait("Scan barcode", 20);
    b.d.wallet_mut()
        .show_code(b"1234567890")
        .expect("the number of the bag");
    b.wait("seal now", 20);
    b.run(1000);
    b.d.wallet_mut().power_cycle().expect("off and on");
    b.wait("By using this", 90);
}

fn pin(b: &mut Bench) {
    b.enter_past("By using this");
    b.wait("confirm the number", 20);
    b.run(500);
    b.enter_past("confirm the number");
    b.wait("Choose PIN Code", 20);
    b.run(500);
    b.press("enter");
    b.run(1500);
    b.press("enter");
    b.wait("WARNING", 10);
    b.run(500);
    for _ in 0..6 {
        b.press("down");
    }
    b.run(500);
    b.press("6");
    b.wait("Enter first part", 20);
    b.stock_pin();
    // The second display chip soon puts its cursor over the last letter of "Confirm PIN value".
    b.wait("Confirm PIN valu", 30);
    b.stock_pin();
    b.wait("Import Existing", 60);
}

/// The stock Mk4 factory test. Save the bagged state so PIN setup can be resumed.
fn mk4(b: &mut Bench, states: &Path) {
    let bagged = states.join("5-bagged.state");
    let ready = states.join("6-pin.state");
    if ready.exists() {
        b.load(&ready);
        b.wait("Import Existing", 20);
        return;
    }
    if bagged.exists() {
        b.load(&bagged);
    } else {
        b.blank_card(0);
        b.run(16_000);
        b.press("enter");
        b.run(600);
        b.press("enter");
        b.run(6_000);
        b.d.wallet_mut().nfc_tap().expect("a phone at the display");
        b.run(4_000);
        b.keys("123456789");
        for key in ["cancel", "0", "enter"] {
            b.press(key);
        }
        // The sixth OK would reach the microSD test, which treats a key as an abort.
        for wait in [1500, 1000, 1000, 1000, 1000] {
            b.run(wait);
            b.press("enter");
        }
        b.run(1500);
        b.picture("factory-card-question");
        for (without, with) in [(1200, &[5500][..]), (1400, &[800, 4000][..])] {
            b.d.wallet_mut().eject_card(0).expect("the card out");
            b.run(without);
            b.blank_card(0);
            for &step in with {
                b.run(step);
            }
            b.picture("factory-card");
        }
        b.d.wallet_mut().eject_card(0).expect("the card out");
        b.run(700);
        b.run(5000);
        b.picture("factory-card-out");
        b.press("enter");
        b.run(1500);
        b.picture("factory-menu");
        // The stock factory screen requests a serial number from the workstation.
        b.scenario(concat!(
            "usb send ",
            "8e62616769313233343536373839300000000000000000000000000000000000",
            "0000000000000000000000000000000000000000000000000000000000000000\n",
            "usb expect 8e61736369 within 20s\n",
            "run 1s\n",
        ));
        b.d.wallet_mut().power_cycle().expect("off and on");
        b.run(14_000);
        b.picture("bagged");
        b.save(&bagged);
    }
    for wait in [1100, 1500, 1800, 1600] {
        b.press("enter");
        b.run(wait);
    }
    b.scenario(concat!(
        "repeat 20\n",
        "  press 8\n",
        "  settle 200ms within 10s\n",
        "end\n",
        "press 6\n",
        "run 800ms\n",
    ));
    for delay in [3200, 2800] {
        b.keys(PIN[0]);
        b.press("enter");
        b.run(delay);
        b.press("enter");
        b.run(1000);
        b.keys(PIN[1]);
        b.press("enter");
        b.run(if delay == 3200 { 6400 } else { 9500 });
    }
    b.wait("Import Existing", 60);
    b.picture("pin-ready");
    b.save(&ready);
}
