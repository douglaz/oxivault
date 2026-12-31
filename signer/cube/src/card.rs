use oxivault_signer_files::{Block, Blocks, CardError, Store};

use crate::{Deadline, SPI1, feed, gpio, output, pin, read, retry, spi_clock, spi_init, write};

const CS: u32 = 13;
const READ_MS: u32 = 100;
const WRITE_MS: u32 = 500;

pub struct Card {
    block_address: bool,
}

impl Card {
    pub fn open() -> Result<Self, CardError> {
        // With a pull-up, an empty slot reads as ones.
        pin(26, 71, 0x0011_0000);
        pin(27, 83, 0x0000_1f00);
        pin(28, 70, 0x0000_1f00);
        output(29, CS, true);
        Self::speed(350_000);
        for _ in 0..10 {
            Self::byte(0xff)?;
        }
        let version = Self::transaction(0, 0, |status| match status {
            1 => Ok(()),
            0xff => Err(CardError::Missing),
            _ => Err(CardError::Strange),
        });
        version?;
        let v2 = Self::transaction(8, 0x1aa, |status| match status {
            1 => {
                let mut answer = [0; 4];
                for part in &mut answer {
                    *part = Self::byte(0xff)?;
                }
                if answer[2..] == [1, 0xaa] {
                    Ok(true)
                } else {
                    Err(CardError::Strange)
                }
            }
            5 => Ok(false),
            _ => Err(CardError::Strange),
        })?;
        let deadline = Deadline::after(1_000);
        loop {
            Self::transaction(55, 0, |status| Self::idle_status(status).map(|_| ()))?;
            if Self::transaction(41, if v2 { 1 << 30 } else { 0 }, Self::idle_status)? {
                break;
            }
            if !deadline.pending() {
                return Err(CardError::Strange);
            }
        }
        let block_address = Self::transaction(58, 0, |status| {
            Self::good(status)?;
            let first = Self::byte(0xff)?;
            for _ in 0..3 {
                Self::byte(0xff)?;
            }
            Ok(v2 && first & 0x40 != 0)
        })?;
        if !block_address {
            Self::transaction(16, 512, Self::good)?;
        }
        Self::speed(12_000_000);
        Ok(Self { block_address })
    }

    fn speed(rate: u32) {
        let divider = spi_clock(SPI1).div_ceil(rate).next_multiple_of(2);
        spi_init(SPI1, divider, 8, 0);
        write(SPI1, 0, 7 << 16);
        write(SPI1, 8, 1);
        write(SPI1, 0x10, 2);
    }

    fn idle_status(status: u8) -> Result<bool, CardError> {
        match status {
            0 => Ok(true),
            1 => Ok(false),
            0xff => Err(CardError::Missing),
            _ => Err(CardError::Strange),
        }
    }

    fn good(status: u8) -> Result<(), CardError> {
        match status {
            0 => Ok(()),
            0xff => Err(CardError::Missing),
            _ => Err(CardError::Broken),
        }
    }

    fn byte(value: u8) -> Result<u8, CardError> {
        if !retry(|| read(SPI1, 0x28) & 2 != 0) {
            return Err(CardError::Broken);
        }
        write(SPI1, 0x60, u32::from(value));
        if !retry(|| read(SPI1, 0x28) & 8 != 0) {
            return Err(CardError::Broken);
        }
        Ok(read(SPI1, 0x60) as u8)
    }

    fn transaction<T>(
        command: u8,
        argument: u32,
        action: impl FnOnce(u8) -> Result<T, CardError>,
    ) -> Result<T, CardError> {
        gpio(CS, false);
        let result = (|| {
            let [a, b, c, d] = argument.to_be_bytes();
            let bytes = [0x40 | command, a, b, c, d];
            let mut crc = 0u8;
            for byte in bytes {
                Self::byte(byte)?;
                crc ^= byte;
                for _ in 0..8 {
                    crc = (crc << 1) ^ if crc & 0x80 != 0 { 0x12 } else { 0 };
                }
            }
            Self::byte(crc | 1)?;
            for _ in 0..16 {
                let status = Self::byte(0xff)?;
                if status & 0x80 == 0 {
                    return action(status);
                }
            }
            action(0xff)
        })();
        gpio(CS, true);
        let trail = Self::byte(0xff);
        feed();
        result.and_then(|value| trail.map(|_| value))
    }

    fn address(&self, number: u32) -> Result<u32, CardError> {
        if self.block_address {
            Ok(number)
        } else {
            number.checked_mul(512).ok_or(CardError::Broken)
        }
    }

    fn response(milliseconds: u32) -> Result<u8, CardError> {
        let deadline = Deadline::after(milliseconds);
        while deadline.pending() {
            let response = Self::byte(0xff)?;
            if response != 0xff {
                return Ok(response);
            }
        }
        Err(CardError::Broken)
    }
}

impl Blocks for Card {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        Self::transaction(17, self.address(number)?, |status| {
            Self::good(status)?;
            if Self::response(READ_MS)? != 0xfe {
                return Err(CardError::Broken);
            }
            for byte in &mut *bytes {
                *byte = Self::byte(0xff)?;
            }
            let received = u16::from_be_bytes([Self::byte(0xff)?, Self::byte(0xff)?]);
            if received != crc16(bytes) {
                return Err(CardError::Broken);
            }
            Ok(())
        })
    }
}

impl Store for Card {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        Self::transaction(24, self.address(number)?, |status| {
            Self::good(status)?;
            Self::byte(0xfe)?;
            for &byte in bytes {
                Self::byte(byte)?;
            }
            for byte in crc16(bytes).to_be_bytes() {
                Self::byte(byte)?;
            }
            if Self::response(WRITE_MS)? & 0x1f != 5 {
                return Err(CardError::Broken);
            }
            let deadline = Deadline::after(WRITE_MS);
            while deadline.pending() {
                if Self::byte(0xff)? == 0xff {
                    return Ok(());
                }
            }
            Err(CardError::Broken)
        })
    }
}

/// SD's CRC16, most significant bit first, with an initial value of zero.
fn crc16(bytes: &Block) -> u16 {
    let mut crc = 0;
    for &byte in bytes {
        crc ^= u16::from(byte) << 8;
        for _ in 0..8 {
            crc = (crc << 1) ^ if crc & 0x8000 != 0 { 0x1021 } else { 0 };
        }
    }
    crc
}
