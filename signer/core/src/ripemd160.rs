//! How RIPEMD-160 mixes one block into its state. The names are those of "RIPEMD-160: A
//! Strengthened Version of RIPEMD" by Dobbertin, Bosselaers and Preneel, appendix A.

use crate::hash::Compress;

const INITIAL: [u32; 5] = [
    0x6745_2301,
    0xefcd_ab89,
    0x98ba_dcfe,
    0x1032_5476,
    0xc3d2_e1f0,
];

/// Added constants, one for each group of 16 steps. The second list is for the parallel line.
const K: [u32; 5] = [0, 0x5a82_7999, 0x6ed9_eba1, 0x8f1b_bcdc, 0xa953_fd4e];
const K_PARALLEL: [u32; 5] = [0x50a2_8be6, 0x5c4d_d124, 0x6d70_3ef3, 0x7a6d_76e9, 0];

/// Which word of the block each step uses.
#[rustfmt::skip]
const R: [usize; 80] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
    3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
    1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
    4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
];
#[rustfmt::skip]
const R_PARALLEL: [usize; 80] = [
    5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
    6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
    15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
    8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
    12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
];

/// How far each step rotates.
#[rustfmt::skip]
const S: [u32; 80] = [
    11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
    7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
    11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
    11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
    9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
];
#[rustfmt::skip]
const S_PARALLEL: [u32; 80] = [
    8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
    9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
    9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
    15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
    8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
];

pub(crate) struct Ripemd160 {
    h: [u32; 5],
}

impl Ripemd160 {
    pub(crate) fn new() -> Self {
        Ripemd160 { h: INITIAL }
    }

    pub(crate) fn to_bytes(&self) -> [u8; 20] {
        let mut bytes = [0; 20];
        for i in 0..5 {
            let word = self.h[i].to_le_bytes();
            bytes[4 * i] = word[0];
            bytes[4 * i + 1] = word[1];
            bytes[4 * i + 2] = word[2];
            bytes[4 * i + 3] = word[3];
        }
        bytes
    }
}

impl Compress<64> for Ripemd160 {
    fn compress(&mut self, block: &[u8; 64]) {
        let x = words(block);
        let mut left = self.h;
        let mut right = self.h;
        for j in 0..80 {
            left = step(&left, j / 16, x[R[j]], K[j / 16], S[j]);
            right = step(
                &right,
                4 - j / 16,
                x[R_PARALLEL[j]],
                K_PARALLEL[j / 16],
                S_PARALLEL[j],
            );
        }
        let h = self.h;
        self.h = [
            h[1].wrapping_add(left[2]).wrapping_add(right[3]),
            h[2].wrapping_add(left[3]).wrapping_add(right[4]),
            h[3].wrapping_add(left[4]).wrapping_add(right[0]),
            h[4].wrapping_add(left[0]).wrapping_add(right[1]),
            h[0].wrapping_add(left[1]).wrapping_add(right[2]),
        ];
    }
}

/// The block as 16 words, lowest byte first.
fn words(block: &[u8; 64]) -> [u32; 16] {
    let mut x = [0; 16];
    for i in 0..16 {
        x[i] = u32::from_le_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    x
}

/// One step of one line. `group` picks the function, `word` and `k` are added, `s` rotates.
fn step(line: &[u32; 5], group: usize, word: u32, k: u32, s: u32) -> [u32; 5] {
    let [a, b, c, d, e] = *line;
    let t = a
        .wrapping_add(f(group, b, c, d))
        .wrapping_add(word)
        .wrapping_add(k)
        .rotate_left(s)
        .wrapping_add(e);
    [e, t, b, c.rotate_left(10), d]
}

/// The five nonlinear functions.
fn f(group: usize, x: u32, y: u32, z: u32) -> u32 {
    match group {
        0 => x ^ y ^ z,
        1 => (x & y) | (!x & z),
        2 => (x | !y) ^ z,
        3 => (x & z) | (y & !z),
        _ => x ^ (y | !z),
    }
}
