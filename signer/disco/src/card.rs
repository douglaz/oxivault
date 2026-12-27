use oxivault_signer_files::{Block, Blocks, CardError, Store};

use crate::{GPIO, RCC, change, delay, gpio, millis, read, write};

const SDIO: usize = 0x4001_2C00;
const STATUS: usize = SDIO + 0x34;
const CLEAR: usize = SDIO + 0x38;
const FIFO: usize = SDIO + 0x80;
const DATA_ERRORS: u32 = 0x3A;
const R1_ERRORS: u32 = 0xFDFF_E008;

pub struct Card {
    rca: u32,
    high_capacity: bool,
    read_only: bool,
}

/// A card, and what happens after each of its blocks.
pub struct Fed<F>(pub Card, pub F);

impl<F: Fn()> Blocks for Fed<F> {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.0.block(number, bytes)?;
        self.1();
        Ok(())
    }
}

impl<F: Fn()> Store for Fed<F> {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        self.0.write(number, bytes)?;
        self.1();
        Ok(())
    }
}

impl Card {
    pub fn inserted() -> bool {
        read(GPIO + 6 * 0x400 + 0x10) & 4 == 0
    }

    pub fn start() -> Result<Self, CardError> {
        gpio(6, 2, 0, 0, false, 1);
        present()?;
        for pin in 8..=11 {
            gpio(2, pin, 2, 12, false, 1);
        }
        gpio(2, 12, 2, 12, false, 0);
        gpio(3, 2, 2, 12, false, 1);
        change(RCC + 0x44, 0, 1 << 11);
        write(SDIO, 0);
        write(SDIO + 4, 118);
        write(SDIO, 3);
        write(SDIO + 4, (1 << 8) | 118);
        delay(2);
        cmd(0, 0, Response::None)?;
        let version2 = match cmd(8, 0x1AA, Response::Short) {
            Ok(response) if response & 0xFFF == 0x1AA => true,
            Ok(_) => return Err(CardError::Strange),
            Err(CardError::Strange) => false,
            Err(other) => return Err(other),
        };
        let since = millis();
        let ocr = loop {
            cmd(55, 0, Response::Short)?;
            let ocr = cmd(41, 0x00FF_8000 | ((version2 as u32) << 30), Response::Ocr)?;
            if ocr & (1 << 31) != 0 {
                break ocr;
            }
            if millis().wrapping_sub(since) >= 1000 {
                return Err(CardError::Strange);
            }
            delay(10);
        };
        cmd(2, 0, Response::Long)?;
        let rca = cmd(3, 0, Response::Short)? & 0xFFFF_0000;
        if rca == 0 {
            return Err(CardError::Strange);
        }
        cmd(9, rca, Response::Long)?;
        // The end of the CSD: PERM_WRITE_PROTECT and TMP_WRITE_PROTECT.
        let read_only = read(SDIO + 0x20) & (3 << 12) != 0;
        r1(7, rca)?;
        let high_capacity = ocr & (1 << 30) != 0;
        if !high_capacity {
            r1(16, 512)?;
        }
        // One data lane. Divide 48 MHz by six to keep the polling FIFO well within reach.
        write(SDIO + 4, (1 << 8) | 4);
        Ok(Self {
            rca,
            high_capacity,
            read_only,
        })
    }

    /// Whether the card says that nobody may write to it.
    pub fn read_only(&self) -> bool {
        self.read_only
    }

    fn address(&self, number: u32) -> Result<u32, CardError> {
        if self.high_capacity {
            Ok(number)
        } else {
            number.checked_mul(512).ok_or(CardError::Broken)
        }
    }
}

impl Blocks for Card {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        let address = self.address(number)?;
        setup_data();
        write(SDIO + 0x2C, (9 << 4) | 3);
        r1(17, address)?;
        let since = millis();
        for burst in bytes.as_chunks_mut::<32>().0 {
            wait_data(1 << 15, since, 300)?;
            for word in burst.as_chunks_mut::<4>().0 {
                *word = read(FIFO).to_le_bytes();
            }
        }
        wait_data(1 << 8, since, 300)?;
        write(SDIO + 0x2C, 0);
        Ok(())
    }
}

impl Store for Card {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        let address = self.address(number)?;
        setup_data();
        r1(24, address)?;
        write(SDIO + 0x2C, (9 << 4) | 1);
        let since = millis();
        for burst in bytes.as_chunks::<32>().0 {
            wait_data(1 << 14, since, 300)?;
            for word in burst.as_chunks::<4>().0 {
                write(FIFO, u32::from_le_bytes(*word));
            }
        }
        wait_data(1 << 8, since, 300)?;
        write(SDIO + 0x2C, 0);
        // DATAEND ends the transport, not the card's internal programming.
        while millis().wrapping_sub(since) < 1000 {
            let status = r1(13, self.rca)?;
            if (status >> 8) & 0x1F == 9 {
                return Ok(());
            }
            delay(2);
        }
        Err(CardError::Broken)
    }
}

fn setup_data() {
    write(SDIO + 0x2C, 9 << 4);
    write(CLEAR, 0x5FF);
    write(SDIO + 0x24, 2_400_000);
    write(SDIO + 0x28, 512);
}

fn present() -> Result<(), CardError> {
    if Card::inserted() {
        Ok(())
    } else {
        Err(CardError::Missing)
    }
}

fn wait_data(mask: u32, since: u32, timeout: u32) -> Result<(), CardError> {
    loop {
        present()?;
        let status = read(STATUS);
        if status & DATA_ERRORS != 0 || millis().wrapping_sub(since) >= timeout {
            return Err(CardError::Broken);
        }
        if status & mask != 0 {
            return Ok(());
        }
    }
}

#[derive(Clone, Copy)]
enum Response {
    None,
    Short,
    Long,
    Ocr,
}

fn cmd(number: u32, argument: u32, kind: Response) -> Result<u32, CardError> {
    present()?;
    write(CLEAR, 0xC5);
    write(SDIO + 8, argument);
    let (response, done) = match kind {
        Response::None => (0, 0x80),
        Response::Ocr => (1, 0x41),
        Response::Short => (1, 0x40),
        Response::Long => (3, 0x40),
    };
    write(SDIO + 0x0C, (1 << 10) | (response << 6) | number);
    let since = millis();
    loop {
        present()?;
        let status = read(STATUS);
        if status & done != 0 {
            return Ok(read(SDIO + 0x14));
        }
        if status & 5 != 0 || millis().wrapping_sub(since) >= 80 {
            return Err(CardError::Strange);
        }
    }
}

fn r1(number: u32, argument: u32) -> Result<u32, CardError> {
    let status = cmd(number, argument, Response::Short)?;
    if status & (1 << 25) != 0 {
        return Err(CardError::Locked);
    }
    if status & R1_ERRORS != 0 || read(SDIO + 0x10) & 0x3F != number {
        return Err(CardError::Broken);
    }
    Ok(status)
}
