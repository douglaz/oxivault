use crate::{RCC, change, gpio, millis, read, write};

const I2C: usize = 0x4000_5400;

/// The controller at the address that answered, and what it says it is. ST and Specter know different
/// numbers for the same part, so the number is only for people.
#[derive(Clone, Copy)]
pub struct Touch {
    pub address: u8,
    pub id: u8,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fingers {
    None,
    One(u32, u32),
    More,
}

#[derive(Debug)]
pub struct TouchError;

impl Touch {
    pub fn start() -> Result<Self, TouchError> {
        gpio(1, 8, 2, 4, true, 1);
        gpio(1, 9, 2, 4, true, 1);
        change(RCC + 0x40, 0, 1 << 21);
        for address in [0x2A, 0x38] {
            restart();
            if let Ok(id) = register(address, 0xA8) {
                return Ok(Self { address, id });
            }
        }
        Err(TouchError)
    }

    pub fn fingers(&self) -> Result<Fingers, TouchError> {
        let read = |offset| register(self.address, offset).map_err(|()| TouchError);
        match read(2)? & 15 {
            1 => {}
            2 => return Ok(Fingers::More),
            // The controller holds at most two. It says 15 when it has just woken up.
            _ => return Ok(Fingers::None),
        }
        let raw_x = u32::from(u16::from_be_bytes([read(3)? & 15, read(4)?]));
        let raw_y = u32::from(u16::from_be_bytes([read(5)? & 15, read(6)?]));
        if raw_x >= 480 || raw_y >= 800 {
            return Err(TouchError);
        }
        Ok(Fingers::One(raw_y, 479 - raw_x))
    }
}

fn restart() {
    change(RCC + 0x20, 0, 1 << 21);
    change(RCC + 0x20, 1 << 21, 0);
    write(I2C, 0);
    write(I2C + 4, 42);
    write(I2C + 8, 1 << 14);
    write(I2C + 0x1C, 210); // 100 kHz with APB1 at 42 MHz
    write(I2C + 0x20, 43);
    write(I2C, 1);
}

fn register(address: u8, register: u8) -> Result<u8, ()> {
    let call = || {
        start(address << 1)?;
        read(I2C + 0x18); // clear ADDR
        write(I2C + 0x10, register.into());
        status(1 << 2)?; // byte sent
        start((address << 1) | 1)?;
        // For one byte, clear ACK before ADDR, set STOP before reading DR.
        read(I2C + 0x18);
        change(I2C, 0, 1 << 9);
        status(1 << 6)?;
        Ok(read(I2C + 0x10) as u8)
    };
    let result = call();
    if result.is_err() {
        change(I2C, 0, 1 << 9);
        restart();
    }
    result
}

fn start(address: u8) -> Result<(), ()> {
    change(I2C, 0, 1 << 8);
    status(1)?;
    write(I2C + 0x10, address.into());
    status(1 << 1)
}

fn status(mask: u32) -> Result<(), ()> {
    let since = millis();
    loop {
        let flags = read(I2C + 0x14);
        if flags & 0x0F00 != 0 || millis().wrapping_sub(since) >= 12 {
            return Err(());
        }
        if flags & mask != 0 {
            return Ok(());
        }
    }
}
