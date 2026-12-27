//! Addresses against the `bitcoin` crate, on random scripts of every kind.

use bitcoin::{Address, Network, ScriptBuf};
use oxivault_signer_core as core;

mod common;
use common::Random;

#[test]
fn random_addresses() {
    let mut random = Random(5);
    let mut with_address = 0;
    for case in 0..60_000 {
        let mut body = |length: usize| -> Vec<u8> {
            let zeros = if random.below(8) == 0 { length / 2 } else { 0 };
            (0..length)
                .map(|i| if i < zeros { 0 } else { random.next() as u8 })
                .collect()
        };
        let mut script = match case % 6 {
            0 => [&[0x76, 0xa9, 0x14][..], &body(20), &[0x88, 0xac]].concat(),
            1 => [&[0xa9, 0x14][..], &body(20), &[0x87]].concat(),
            2 => [&[0x00, 0x14][..], &body(20)].concat(),
            3 => [&[0x00, 0x20][..], &body(32)].concat(),
            4 => {
                let length = 1 + case / 6 % 41;
                let version = 0x4f + (case / 6 % 19) as u8;
                [&[version, length as u8][..], &body(length)].concat()
            }
            _ => body(case / 6 % 45),
        };
        // One in five scripts is damaged in one place.
        if !script.is_empty() && random.below(5) == 0 {
            let at = random.below(script.len().min(3));
            script[at] = random.next() as u8;
        }
        let expected = Address::from_script(&ScriptBuf::from(script.clone()), Network::Testnet);
        match (core::address(&script), expected) {
            (Ok(text), Ok(address)) => {
                assert_eq!(text.as_bytes(), address.to_string().as_bytes());
                with_address += 1;
            }
            (Err(core::Refusal::NoAddress), Err(_)) => {}
            (ours, theirs) => panic!("{script:02x?}: {:?}, {theirs:?}", ours.is_ok()),
        }
    }
    println!("{with_address} of 60,000 random scripts have an address, and it is the same");
    assert!(with_address > 30_000);
}
