//! Files that come and go as a series of QR codes (BBQr). The core reads and writes the letters. What
//! is here unpacks compressed files and draws the codes, with a library for each.

use crate::{decimal, Line};
use core::mem::MaybeUninit;
use miniz_oxide::inflate::core::inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
use miniz_oxide::inflate::core::{decompress, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;
use oxivault_signer_core::{Joiner, Refusal, Splitter};
use qrcodegen_no_heap::{Mask, QrCode, QrCodeEcc, Version};

use zeroize::Zeroize;

/// What unpacking a file needs to remember.
pub struct Unpacker(DecompressorOxide);

impl Unpacker {
    /// The library's own function would need 10 KB of the stack for a moment, and cannot be used for a
    /// static variable.
    #[allow(unsafe_code, clippy::new_without_default)]
    pub const fn new() -> Self {
        // SAFETY: the library says that a new one has all fields set to 0. They are integers, and the
        // state, whose number 0 is the start. The compiler evaluates this constant, and refuses it if a
        // field cannot be zero.
        const ZERO: DecompressorOxide = unsafe { MaybeUninit::zeroed().assume_init() };
        Unpacker(ZERO)
    }
}

/// Codes of one size.
#[derive(Clone, Copy)]
pub struct Size {
    pub version: u8,
    /// How many letters fit, with the least error correction (ISO/IEC 18004, table 7).
    pub letters: usize,
}

/// Large squares are easier to read, but small ones make fewer codes.
pub const SIZES: [Size; 2] = [
    Size {
        version: 13,
        letters: 619,
    },
    Size {
        version: 23,
        letters: 1588,
    },
];
const ADDRESS_SIZE: Size = Size {
    version: 4,
    letters: 78,
};
/// For the address of a key and of a script on a display of 64 lines, and for 12 and 24 seed words.
const SMALL_SIZES: [Size; 2] = [
    Size {
        version: 2,
        letters: 47,
    },
    Size {
        version: 3,
        letters: 77,
    },
];
const BORDER: usize = 4;
/// Somebody who draws a code by hand gets so many squares at a time, in each direction.
const PART: usize = 5;
const LETTERS: usize = SIZES[1].letters;
const BUFFER: usize = Version::new(SIZES[1].version).buffer_len();

impl Size {
    pub const fn squares(self) -> usize {
        17 + 4 * self.version as usize
    }

    /// With the empty border of four squares that a reader needs.
    pub const fn width(self) -> usize {
        self.squares() + 2 * BORDER
    }
}

/// A code that is ready to be drawn.
pub struct Code<'a> {
    pub size: Size,
    code: QrCode<'a>,
}

impl Code<'_> {
    /// Whether the square is black.
    pub fn dark(&self, x: usize, y: usize) -> bool {
        self.code.get_module(x as i32, y as i32)
    }
}

/// A few squares of a code, which somebody draws on paper before the next ones come.
pub struct CodePart<'a> {
    code: &'a Code<'a>,
    index: usize,
}

impl<'a> CodePart<'a> {
    pub fn new(code: &'a Code<'a>, index: usize) -> Self {
        CodePart { code, index }
    }

    fn across(&self) -> usize {
        self.code.size.squares().div_ceil(PART)
    }

    pub fn is_first(&self) -> bool {
        self.index == 0
    }

    pub fn is_last(&self) -> bool {
        self.index + 1 == self.across() * self.across()
    }

    /// The letter goes down the code and the number across it, and then it says how many parts there are.
    pub fn place(&self) -> [Line<10>; 2] {
        let across = self.across();
        let (row, column) = (self.index / across, self.index % across);
        let [number, all] = [self.index + 1, across * across].map(|n| decimal(n as u32));
        [
            Line::of(&[&[b'A' + row as u8, b'1' + column as u8]]).unwrap_or_default(),
            Line::of(&[number.as_bytes(), b" of ", all.as_bytes()]).unwrap_or_default(),
        ]
    }

    pub fn title(&self) -> Line<26> {
        let [place, number] = self.place();
        Line::of(&[b"Hide this: ", place.as_bytes(), b", ", number.as_bytes()]).unwrap_or_default()
    }

    /// Paints the part as on paper: black squares, and a dot in the middle of those that stay white, so that all
    /// can be counted. Each has so many pixels. `fill` gets the left and upper edge, the width, the height, and
    /// whether it is black.
    pub fn paint(&self, pixels: usize, mut fill: impl FnMut(usize, usize, usize, usize, bool)) {
        let (squares, across) = (self.code.size.squares(), self.across());
        let (left, top) = (self.index % across * PART, self.index / across * PART);
        // The last parts may be smaller.
        let (width, height) = (PART.min(squares - left), PART.min(squares - top));
        fill(0, 0, width * pixels + 1, height * pixels + 1, false);
        let dot = pixels / 12 + 1;
        for y in 0..height {
            for x in 0..width {
                let (side, edge) = if self.code.dark(left + x, top + y) {
                    (pixels - 1, 1)
                } else {
                    (dot, (pixels - dot) / 2 + 1)
                };
                fill(x * pixels + edge, y * pixels + edge, side, side, true);
            }
        }
    }
}

/// The memory for drawing codes.
pub struct Painter {
    text: [u8; LETTERS],
    scratch: [u8; BUFFER],
    code: [u8; BUFFER],
    /// One of eight ways to mix light and dark squares. The code says which one, so that every reader
    /// knows. Without a choice all are tried.
    mask: Option<Mask>,
}

impl Painter {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        Painter {
            text: [0; LETTERS],
            scratch: [0; BUFFER],
            code: [0; BUFFER],
            mask: None,
        }
    }

    /// Keep the device's mask setting across wallets.
    pub(crate) fn wipe(&mut self) {
        self.text.zeroize();
        self.scratch.zeroize();
        self.code.zeroize();
    }

    /// Does not look for the best mask, which takes longer than all the rest. The letters of a series are
    /// as good as random, so none of them makes a pattern that a reader takes for something else.
    pub fn hurry(&mut self) {
        self.mask = Some(Mask::new(0));
    }

    /// Makes the code for a part of a file.
    pub fn part(
        &mut self,
        splitter: &Splitter<'_>,
        index: usize,
        size: Size,
    ) -> Result<Code<'_>, Refusal> {
        let length = splitter.part(index, &mut self.text)?;
        self.letters(length, size)
    }

    /// Makes ASCII text as one code of the smaller size. It holds 425 characters of any kind.
    pub fn text(&mut self, text: &[u8]) -> Result<Code<'_>, Refusal> {
        self.plain(text, SIZES[0])
    }

    /// A compact code so the receiving address can stay on the same screen.
    pub fn address(&mut self, text: &[u8]) -> Result<Code<'_>, Refusal> {
        self.plain(text, ADDRESS_SIZE)
    }

    /// The 48 or 96 digits of seed words, as the smallest code that holds them.
    pub(crate) fn seed(&mut self, digits: &[u8]) -> Result<Code<'_>, Refusal> {
        self.plain(digits, SMALL_SIZES[usize::from(digits.len() > 48)])
    }

    /// Bech32 addresses may be all uppercase. This lets QR use its compact alphanumeric mode.
    pub(crate) fn oled_address(&mut self, text: &[u8]) -> Result<Code<'_>, Refusal> {
        let place = self
            .text
            .get_mut(..text.len())
            .ok_or(Refusal::CodesTooLarge)?;
        place.copy_from_slice(text);
        place.make_ascii_uppercase();
        let [short, long] = SMALL_SIZES;
        let size = if text.len() <= short.letters {
            short
        } else {
            long
        };
        self.letters(text.len(), size)
    }

    fn plain(&mut self, text: &[u8], size: Size) -> Result<Code<'_>, Refusal> {
        let place = self.text.get_mut(..text.len());
        place.ok_or(Refusal::CodesTooLarge)?.copy_from_slice(text);
        self.letters(text.len(), size)
    }

    fn letters(&mut self, length: usize, size: Size) -> Result<Code<'_>, Refusal> {
        let text = core::str::from_utf8(&self.text[..length]).map_err(|_| Refusal::OutOfRange)?;
        // Every code of a series has the same version, or the picture would jump at the last one.
        let version = Version::new(size.version);
        let code = QrCode::encode_text(
            text,
            &mut self.scratch,
            &mut self.code,
            QrCodeEcc::Low,
            version,
            version,
            self.mask,
            true,
        );
        let code = code.map_err(|_| Refusal::CodesTooLarge)?;
        Ok(Code { size, code })
    }
}

/// Writes a file whose parts are all here to the start of the memory, and gives its length.
pub fn joined(
    joiner: &Joiner,
    unpacker: &mut Unpacker,
    memory: &mut [u8],
) -> Option<Result<usize, Refusal>> {
    let bytes = joiner.joined()?;
    if joiner.is_compressed() {
        return Some(unpack(unpacker, bytes, memory));
    }
    let Some(place) = memory.get_mut(..bytes.len()) else {
        return Some(Err(Refusal::CodesTooLarge));
    };
    place.copy_from_slice(bytes);
    Some(Ok(bytes.len()))
}

/// Unpacks a whole file (RFC 1951). It never writes more than the memory holds.
fn unpack(unpacker: &mut Unpacker, packed: &[u8], memory: &mut [u8]) -> Result<usize, Refusal> {
    unpacker.0.init();
    let flags = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    let (status, read, written) = decompress(&mut unpacker.0, packed, memory, 0, flags);
    match status {
        TINFLStatus::Done if read == packed.len() => Ok(written),
        TINFLStatus::HasMoreOutput => Err(Refusal::CodesTooLarge),
        _ => Err(Refusal::CodeDamaged),
    }
}
