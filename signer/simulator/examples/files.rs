//! files FOLDER: writes the files of the journeys on the STM32F469I-DISCO and on the Maix Cube, all for the
//! test words.

#[path = "../tests/common/mod.rs"]
mod common;

use common::scenes::{scene, three_coins};
use common::{at, payment, psbt, psbt_among, shop, taproot, To};
use oxivault_signer_core::{descriptor_checksum, MAX_INPUTS, MAX_OUTPUTS};

fn main() {
    let folder = std::env::args().nth(1).expect("a folder");
    let folder = std::path::Path::new(&folder);
    let write = |name: &str, bytes: &[u8]| std::fs::write(folder.join(name), bytes).expect(name);

    let shared = include_str!("../../compare/data/shared-approval.txt");
    let list = shared.lines().nth(1).expect("a list").as_bytes();
    let sum = descriptor_checksum(list).expect("a list of keys");
    write("list.wallet", &[list, b"#", &sum].concat());
    write("payment.psbt", &payment());
    for name in [
        "outputs",
        "no-payment",
        "refusals",
        "no-previous",
        "too-large",
    ] {
        for (i, (_, bytes)) in scene(name).files.iter().enumerate() {
            let name = if i == 0 {
                name.into()
            } else {
                format!("{name}-{i}")
            };
            write(&format!("{name}.psbt"), bytes);
        }
    }
    // Somebody else's fingerprint is as good as none.
    let mut other = payment();
    let own = common::master().fingerprint();
    for i in 0..other.len() - 4 {
        if other[i..i + 4] == own {
            other[i] ^= 1;
        }
    }
    write("other.psbt", &other);
    let all = 21_000_000 * 100_000_000;
    let coins = [(at(false, 0), all)];
    write("everything.psbt", &psbt(&coins, &[(all, taproot(1))]));
    let many: Vec<_> = (0..64)
        .map(|n| (33_333_333_333_333 / (n as u64 + 1), taproot(n)))
        .collect();
    write("many.psbt", &psbt(&coins, &many));
    write("three.psbt", &three_coins());
    let coins: Vec<_> = (0..12).map(|i| (at(false, i), 40_000_000)).collect();
    write("twelve.psbt", &psbt(&coins, &[(479_990_000, shop())]));

    write("fields.psbt", &common::full_of_fields());
    for n in [1, 20, MAX_INPUTS] {
        write(&format!("tap-{n}.psbt"), &common::tap_payment(n));
    }
    // For the time. The last ones are as large as a file for the signer can be.
    for (inputs, outputs, others) in [
        (2, 2, 0),
        (20, 2, 0),
        (MAX_INPUTS, 2, 0),
        (MAX_INPUTS, MAX_OUTPUTS, 0),
        (5, 2, 1000),
    ] {
        let coins: Vec<_> = (0..inputs as u32)
            .map(|i| (at(i % 2 == 1, i), 10_000_000))
            .collect();
        let paid = 9_000_000 / outputs as u64;
        let mut to: Vec<_> = (1..outputs as u32).map(|_| (paid, shop())).collect();
        to.push((paid, To::Own(at(true, 9))));
        write(
            &format!("time-{inputs}-{outputs}-{others}.psbt"),
            &psbt_among(others, &coins, &to),
        );
    }

    let mut dice = 0x2545_f491_4f6c_dd1d_u64;
    let mut roll = |n: u64| {
        dice ^= dice << 13;
        dice ^= dice >> 7;
        dice ^= dice << 17;
        dice % n
    };
    for i in 0..100 {
        let coins: Vec<_> = (0..1 + roll(4) as u32)
            .map(|i| {
                (
                    at(roll(2) == 1, 100 * i + roll(100) as u32),
                    1_000_000 + roll(1 << 32),
                )
            })
            .collect();
        let all: u64 = coins.iter().map(|(_, amount)| amount).sum();
        let paid = 1000 + roll(all - 100_000);
        let mut outputs = vec![(paid, shop())];
        if roll(4) != 0 {
            outputs.push((all - paid - 5000, To::Own(at(true, roll(1000) as u32))));
        }
        write(&format!("hundred-{i:02}.psbt"), &psbt(&coins, &outputs));
    }
}
