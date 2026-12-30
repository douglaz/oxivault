//! Files that no updater may install, for the tests.

use crate::{image, sign, sum_again, wrap, wrap_for, Header};
use oxivault_signer_core::Model;

/// A file, and what the updater has to say about it.
pub struct Wrong {
    pub name: &'static str,
    pub file: Vec<u8>,
    pub says: &'static str,
}

/// All of them come from one good image.
pub fn files(good: &[u8]) -> Vec<Wrong> {
    files_for(good, Model::Q)
}

pub fn files_for(good: &[u8], model: Model) -> Vec<Wrong> {
    let file = wrap(good);
    let header = |change: &dyn Fn(&mut Header)| {
        let mut header = Header::new(*b"3.0.0\0\0\0", [0x26, 0x12, 0x25, 0, 0, 0, 0, 0]);
        header.devices = model.hardware_bit();
        change(&mut header);
        let mut program = good.to_vec();
        program[0x3f80..0x4000].fill(0);
        wrap(&image(&program, &header))
    };
    let mut other_length = good.to_vec();
    other_length[0x3f80 + 24..][..4].copy_from_slice(&0x8_0000u32.to_le_bytes());
    sign(&mut other_length);
    // The count of images in the file, and the count of parts of the image.
    let changed = |place: usize, value: u8| {
        let mut file = file.clone();
        file[place] = value;
        sum_again(&mut file);
        file
    };
    let not_a_file = "This is not a firmware file.";
    let (other, refused) = match model {
        Model::Q => (Model::Mk4, "not for the Coldcard Q"),
        Model::Mk4 => (Model::Q, "not for the Mk4"),
    };
    [
        ("short", file[..200_000].to_vec(), "wrong size"),
        (
            "no end",
            file[..file.len() - 1].to_vec(),
            // An image of the least size there is becomes too small.
            if good.len() > 0x4_0000 {
                not_a_file
            } else {
                "wrong size"
            },
        ),
        ("zeros", vec![0; 300_000], not_a_file),
        ("no DfuSe", [good, &[0; 512]].concat(), not_a_file),
        ("two images", changed(10, 2), not_a_file),
        ("two parts", changed(11 + 270, 2), not_a_file),
        ("place", wrap_for(good, 0x0800_0000), "for another device"),
        (
            "board",
            header(&|h| h.devices = other.hardware_bit()),
            refused,
        ),
        ("no such key", header(&|h| h.key = 6), "an unknown key"),
        (
            "other key",
            header(&|h| h.key = 1),
            "The signature is wrong",
        ),
        (
            "length",
            wrap(&other_length),
            "The length in the firmware is wrong",
        ),
        (
            "high water",
            header(&|h| h.flags = 1),
            "lock out the official one",
        ),
        ("magic", header(&|h| h.magic = 0), "no Coldcard firmware"),
    ]
    .into_iter()
    .map(|(name, file, says)| Wrong { name, file, says })
    .collect()
}

/// The file with one bit changed, at the place `i` of 50 which are spread over it. Every second one has
/// the check sum that belongs to the change, so that only the image itself can give it away. The places
/// are in the image, or in the DfuSe parts that mean something.
pub fn bit(file: &[u8], i: usize) -> Vec<u8> {
    let mut file = file.to_vec();
    let place = match i {
        0 => 0,
        49 => file.len() - 1,
        _ => 293 + (file.len() - 293 - 17) * (i - 1) / 47,
    };
    file[place] ^= 1 << (i % 8);
    if i % 2 == 1 && i != 49 {
        sum_again(&mut file);
    }
    file
}
