//! Makes firmware images for a Coldcard, as its boot program and its updater want them.
//!
//! What an image looks like: `../core/src/image.rs`, and what a file looks like:
//! `../core/src/unwrapping.rs`. This is the other direction. [`check`] goes through a finished file with
//! the updater's own code.

pub mod send;
pub mod wrong;

use oxivault_signer_core::{
    hash256, Curve, Image, Model, Problem, Updater, HEADER_AT, HEADER_SIZE, PIECE, PIECE_WORDS,
    SHORTEST,
};
use oxivault_signer_curve::Secp256k1;

/// Where an image is in the flash.
pub const FLASH: u32 = 0x0802_0000;
/// The settings of the official firmware begin 0x160000 bytes after the start of the image. An image
/// that reaches them would destroy them.
pub const ROOM: usize = 0x16_0000;

/// The private key that the vendor publishes for developers. It is in `keys/dev-privkey.pem` of CatCard,
/// commit b5da58f, among other places.
#[rustfmt::skip]
const DEVELOPER: [u8; 32] = [
    0xa4, 0xc2, 0x38, 0x13, 0x84, 0x61, 0x65, 0x8f, 0xe0, 0xe1, 0x7a, 0xb1, 0x5d, 0x90, 0xf5, 0x19,
    0x4f, 0x49, 0x3d, 0x34, 0x7a, 0x77, 0xd4, 0x64, 0xee, 0xff, 0xa3, 0x1f, 0x45, 0x4e, 0xa8, 0xdf,
];

/// What the header says beside the length.
#[derive(Clone, Copy)]
pub struct Header {
    pub magic: u32,
    /// Year, month, day, hour, minute, second, two decimal digits in each byte, and two zeros.
    pub date: [u8; 8],
    pub version: [u8; 8],
    pub key: u32,
    pub flags: u32,
    pub devices: u32,
}

impl Header {
    /// For our own images: only for the Coldcard Q, and with no lock against older ones.
    pub fn new(version: [u8; 8], date: [u8; 8]) -> Self {
        Header {
            magic: 0xcc00_1234,
            date,
            version,
            key: 0,
            flags: 0,
            devices: Model::Q.hardware_bit(),
        }
    }
}

/// A program as an image: at least as long as it must be, with a header and a signature.
pub fn image(program: &[u8], header: &Header) -> Vec<u8> {
    assert!(program[HEADER_AT..][..HEADER_SIZE].iter().all(|&b| b == 0));
    let mut image = program.to_vec();
    image.resize(
        program.len().max(SHORTEST as usize).next_multiple_of(512),
        0,
    );
    assert!(image.len() <= ROOM, "the program is too large");
    let fields = [
        &header.magic.to_le_bytes()[..],
        &header.date,
        &header.version,
        &header.key.to_le_bytes(),
        &(image.len() as u32).to_le_bytes(),
        &header.flags.to_le_bytes(),
        &header.devices.to_le_bytes(),
    ]
    .concat();
    image[HEADER_AT..][..fields.len()].copy_from_slice(&fields);
    sign(&mut image);
    image
}

/// Signs an image with the developer key, whatever its header says.
pub fn sign(image: &mut [u8]) {
    let signature = HEADER_AT + 64;
    let signed = [&image[..signature], &image[signature + 64..]].concat();
    let made = Secp256k1.sign(&DEVELOPER, &hash256(&signed));
    image[signature..signature + 64].copy_from_slice(&made.expect("the key is valid"));
}

/// Puts an image into a DfuSe file (ST UM0391).
pub fn wrap(image: &[u8]) -> Vec<u8> {
    wrap_for(image, FLASH)
}

pub fn wrap_for(image: &[u8], place: u32) -> Vec<u8> {
    let number = |n: usize| (n as u32).to_le_bytes();
    let mut name = [0; 255];
    name[..8].copy_from_slice(b"oxivault");
    let mut file = [
        &b"DfuSe\x01"[..],
        &number(11 + 274 + 8 + image.len()),
        &[1],
        b"Target\0\x01\0\0\0",
        &name,
        &number(8 + image.len()),
        &number(1),
        &place.to_le_bytes(),
        &number(image.len()),
        image,
        // The device, product and vendor that the file is for: ST's boot program.
        b"\0\0\x11\xdf\x83\x04\x1a\x01UFD\x10",
    ]
    .concat();
    file.extend(sum(&file).to_le_bytes());
    file
}

/// Gives the file the check sum that belongs to its changed bytes.
pub fn sum_again(file: &mut [u8]) {
    let end = file.len() - 4;
    let sum = sum(&file[..end]);
    file[end..].copy_from_slice(&sum.to_le_bytes());
}

/// CRC-32 as this format has it: without the last inversion.
fn sum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(u32::MAX, |sum, &byte| {
        (0..8).fold(sum ^ byte as u32, |sum, _| {
            sum >> 1 ^ if sum & 1 == 1 { 0xedb8_8320 } else { 0 }
        })
    })
}

/// Takes a file apart as the updater would, and says what it is. Gives the image as well.
pub fn check(file: &[u8]) -> Result<(Image, Vec<u8>), Problem> {
    check_for(file, Model::Q)
}

/// Takes a file apart as the updater for this device would.
pub fn check_for(file: &[u8], model: Model) -> Result<(Image, Vec<u8>), Problem> {
    let mut updater = Updater::new();
    let mut stored = Vec::new();
    updater.open(file.len() as u32)?;
    for piece in file.chunks(PIECE) {
        let mut words = [0; PIECE_WORDS];
        let stores = updater.take(piece, &mut words)?;
        for word in &words[..stores.count] {
            stored.extend(word.to_le_bytes());
        }
    }
    updater.close()?;
    for piece in stored.chunks(PIECE) {
        updater.read_back(piece)?;
    }
    let image = updater.check(model, &Secp256k1)?;
    Ok((image, stored))
}

/// The bytes that a linked program puts into the flash, from the start of an image on. Only what an
/// ELF file for this chip needs is understood here: 32 bits, the lowest byte first.
pub fn program(elf: &[u8]) -> Vec<u8> {
    let half = |at: usize| u16::from_le_bytes([elf[at], elf[at + 1]]) as usize;
    let word = |at: usize| u32::from_le_bytes(elf[at..at + 4].try_into().unwrap());
    assert_eq!(&elf[..6], b"\x7fELF\x01\x01");
    let (table, size, count) = (word(28) as usize, half(42), half(44));
    let mut flash = Vec::new();
    for entry in (0..count).map(|i| table + i * size) {
        let (kind, from, to, length) = (
            word(entry),
            word(entry + 4),
            word(entry + 12),
            word(entry + 16),
        );
        // 1 is for what is loaded. The parts without bytes are variables that start as zero.
        if kind != 1 || length == 0 {
            continue;
        }
        let (from, length) = (from as usize, length as usize);
        let at = to.checked_sub(FLASH).expect("a part before the image") as usize;
        let end = at + length;
        assert!(end <= ROOM, "a part behind the image");
        if flash.len() < end {
            flash.resize(end, 0);
        }
        flash[at..end].copy_from_slice(&elf[from..from + length]);
    }
    flash
}
