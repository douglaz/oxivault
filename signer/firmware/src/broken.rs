//! Normal parts that fail, to try the way back after each. Built with `--cfg broken="panic"` and so on,
//! which only the journeys do.

use crate::normal::Food;
use oxivault_signer_q as q;

pub fn fail(machine: &mut q::Guarded, food: &Food) {
    if cfg!(broken = "panic") {
        panic!();
    }
    if cfg!(broken = "hang") {
        // Interrupts are off, here as everywhere.
        loop {
            core::hint::spin_loop();
        }
    }
    if cfg!(broken = "busy") {
        // It does what earns food, but for nobody.
        loop {
            food.earned(1000);
        }
    }
    if cfg!(broken = "stack") {
        deeper(1);
    }
    if cfg!(broken = "blank") {
        // It works on, but shows nothing. Whoever writes this next may even look at the keys.
        loop {
            machine.keys.down();
        }
    }
}

#[inline(never)]
fn deeper(depth: u32) -> u32 {
    let room = core::hint::black_box([depth; 64]);
    if core::hint::black_box(true) {
        deeper(depth + 1) + core::hint::black_box(&room)[5]
    } else {
        0
    }
}
