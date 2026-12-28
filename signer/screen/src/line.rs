/// Some ASCII text of at most `N` characters.
#[derive(Clone, Copy)]
pub struct Line<const N: usize> {
    bytes: [u8; N],
    length: usize,
}

impl<const N: usize> Default for Line<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> Line<N> {
    pub const fn new() -> Self {
        Line {
            bytes: [0; N],
            length: 0,
        }
    }

    /// Several texts, one after the other. Nothing if they are too long.
    pub fn of(parts: &[&[u8]]) -> Option<Self> {
        let mut line = Self::new();
        for part in parts {
            for &byte in *part {
                line.push(byte).then_some(())?;
            }
        }
        Some(line)
    }

    /// Adds a character, if there is room for it.
    pub fn push(&mut self, byte: u8) -> bool {
        let Some(place) = self.bytes.get_mut(self.length) else {
            return false;
        };
        *place = byte;
        self.length += 1;
        true
    }

    /// Takes the last character away.
    pub fn pop(&mut self) -> Option<u8> {
        self.length = self.length.checked_sub(1)?;
        let byte = self.bytes[self.length];
        self.bytes[self.length] = 0;
        Some(byte)
    }

    pub fn is_full(&self) -> bool {
        self.length == N
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.length]
    }
}

/// A number in decimal.
pub fn decimal(mut number: u32) -> Line<10> {
    let mut digits = Line::<10>::new();
    loop {
        digits.push(b'0' + (number % 10) as u8);
        number /= 10;
        if number == 0 {
            break;
        }
    }
    let length = digits.length;
    digits.bytes[..length].reverse();
    digits
}

pub fn hex(bytes: &[u8; 4]) -> [u8; 8] {
    core::array::from_fn(|i| {
        let half = bytes[i / 2] >> (4 * (1 - i % 2)) & 15;
        b"0123456789abcdef"[half as usize]
    })
}
