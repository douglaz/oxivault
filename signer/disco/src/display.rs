use crate::{
    GPIO, RCC, change, delay, gpio,
    panels::{self, Step},
    read, wait, write,
};

const DSI: usize = 0x4001_6C00;
const LTDC: usize = 0x4001_6800;
const FMC: usize = 0xA000_0140;
const PICTURE: usize = 0xC000_0000;
pub const WIDTH: u32 = 800;
pub const HEIGHT: u32 = 480;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Panel {
    Otm8009a,
    Nt35510,
}

#[derive(Debug)]
pub enum DisplayError {
    Sdram,
    Link,
}

pub struct Display {
    panel: Panel,
}

impl Display {
    pub fn start() -> Result<Self, DisplayError> {
        sdram()?;
        reset(true);

        change(RCC + 0x44, 0, (1 << 26) | (1 << 27));
        // The DSI PHY PLL takes the board's 8 MHz HSE, 8 / 2 * 125 = 500 MHz.
        write(DSI + 0x430, 1 << 24);
        if !wait(DSI + 0x40C, 1 << 12, 1 << 12, 50) {
            return Err(DisplayError::Link);
        }
        change(DSI + 0x430, 0, (125 << 2) | (2 << 11) | 1);
        if !wait(DSI + 0x40C, 1 << 8, 1 << 8, 50) {
            return Err(DisplayError::Link);
        }
        write(DSI + 0xA0, (1 << 1) | (1 << 2)); // digital and clock lanes
        write(DSI + 0xA4, (10 << 8) | 1); // two data lanes
        write(DSI + 0x94, 1);
        write(DSI + 0x08, 4); // 62.5 MHz byte clock / 4 for low-power traffic
        write(DSI + 0x418, 8); // four unit intervals, in ns
        write(DSI + 0x98, (35 << 16) | 35);
        write(DSI + 0x9C, (35 << 24) | (35 << 16));
        write(DSI + 0x2C, 1 << 2); // bus turnaround for panel reads
        write(DSI + 0x68, 0x010F_7F00); // transmit DCS and generic packets in low-power mode

        // Ask in command mode, then start over: the glass gets its settings after a fresh reset.
        write(DSI + 0x34, 1);
        write(DSI + 0x400, (5 << 1) | 1);
        link(true);
        let panel = identify()?;
        link(false);
        reset(panel == Panel::Otm8009a);

        // HSI / 16 * 384 / 7 / 2 = 27.429 MHz pixel clock.
        write(RCC + 0x88, (7 << 28) | (4 << 24) | (384 << 6));
        change(RCC + 0x8C, 3 << 16, 0);
        change(RCC, 0, 1 << 28);
        if !wait(RCC, 1 << 29, 1 << 29, 50) {
            return Err(DisplayError::Link);
        }

        let (vsa, vbp, vfp, program) = match panel {
            Panel::Otm8009a => (1, 15, 16, panels::OTM8009A),
            Panel::Nt35510 => (120, 150, 150, panels::NT35510),
        };
        let (hsa, hbp, hfp) = (2, 34, 34);
        let sum = |x: u32, y: u32| ((x - 1) << 16) | (y - 1);
        let byte_clocks = |pixels| pixels * 62_500 / 27_429;
        for (offset, value) in [
            (0x10, 5),
            (0x18, 16 << 16),
            (0x34, 0),
            (0x38, 0xBF02),
            (0x3C, WIDTH),
            (0x44, 0xFFF),
            (0x48, byte_clocks(hsa)),
            (0x4C, byte_clocks(hbp)),
            (0x50, byte_clocks(WIDTH + hsa + hbp + hfp)),
            (0x54, vsa),
            (0x58, vbp),
            (0x5C, vfp),
            (0x60, HEIGHT),
            (0x400, 5 << 1),
        ] {
            write(DSI + offset, value);
        }
        for (offset, value) in [
            (0x08, sum(hsa, vsa)),
            (0x0C, sum(hsa + hbp, vsa + vbp)),
            (0x10, sum(hsa + hbp + WIDTH, vsa + vbp + HEIGHT)),
            (0x14, sum(hsa + hbp + WIDTH + hfp, vsa + vbp + HEIGHT + vfp)),
            (0x18, 1 | (1 << 28) | (1 << 30) | (1 << 31)),
            (0x88, ((hsa + hbp + WIDTH - 1) << 16) | (hsa + hbp)),
            (0x8C, ((vsa + vbp + HEIGHT - 1) << 16) | (vsa + vbp)),
            (0x94, 2), // RGB565 in SDRAM, converted to RGB888 on the link.
            (0x98, 255),
            (0xA0, 0x607),
            (0xAC, PICTURE as u32),
            (0xB0, ((WIDTH * 2) << 16) | (WIDTH * 2 + 3)),
            (0xB4, HEIGHT),
            (0x84, 1),
        ] {
            write(LTDC + offset, value);
        }

        let mut display = Self { panel };
        display.clear(0);
        write(LTDC + 0x24, 1); // immediate reload of layer registers
        link(true);
        for step in program {
            match step {
                Step::Packet(bytes) => command(bytes)?,
                Step::Wait(ms) => delay(*ms),
            }
        }
        Ok(display)
    }

    pub fn panel(&self) -> Panel {
        self.panel
    }

    pub fn clear(&mut self, color: u16) {
        self.rect(0, 0, WIDTH, HEIGHT, color);
    }

    pub fn rect(&mut self, x: u32, y: u32, width: u32, height: u32, color: u16) {
        for row in y..y.saturating_add(height).min(HEIGHT) {
            for column in x..x.saturating_add(width).min(WIDTH) {
                let address = PICTURE + ((row * WIDTH + column) * 2) as usize;
                // SAFETY: alignment and clipping keep stores inside the configured RGB565 buffer.
                unsafe { core::ptr::write_volatile(address as *mut u16, color) };
            }
        }
    }

    pub fn refresh(&mut self) {
        // SAFETY: finish framebuffer writes before returning to the event loop.
        unsafe { core::arch::asm!("dsb", options(nostack, preserves_flags)) };
    }
}

fn link(on: bool) {
    write(DSI + 4, on as u32);
    write(DSI + 0x404, (on as u32) << 3);
}

fn header(kind: u8, first: u8, second: u8) -> Result<(), DisplayError> {
    if !wait(DSI + 0x74, 1, 1, 35) {
        return Err(DisplayError::Link);
    }
    write(DSI + 0x6C, u32::from_le_bytes([kind, first, second, 0]));
    Ok(())
}

/// Reset with the panel's own line, with the times and the kind of output of ST's driver.
fn reset(open_drain: bool) {
    gpio(7, 7, 1, 0, open_drain, 0);
    write(GPIO + 7 * 0x400 + 0x18, 1 << 23);
    delay(20);
    write(GPIO + 7 * 0x400 + 0x18, 1 << 7);
    delay(20);
}

/// The questions of ST's driver, in its order, then the one of Specter. A panel that is silent or gives
/// another answer is asked the next one. If nothing fits, it is taken for the first one that was built in.
fn identify() -> Result<Panel, DisplayError> {
    Ok(if answer(0x06, 0xDB)? == Some(0x80) {
        Panel::Nt35510
    } else if answer(0x06, 0xDA)? == Some(0x40) {
        Panel::Otm8009a
    } else if answer(0x14, 0xA1)? == Some(0) {
        Panel::Nt35510
    } else {
        Panel::Otm8009a
    })
}

fn answer(kind: u8, register: u8) -> Result<Option<u8>, DisplayError> {
    header(0x37, 1, 0)?;
    header(kind, register, 0)?;
    if !wait(DSI + 0x74, 1 << 4, 0, 35) {
        // Give up the read, which still holds the bus.
        link(false);
        link(true);
        return Ok(None);
    }
    Ok(Some(read(DSI + 0x70) as u8))
}

fn command(bytes: &[u8]) -> Result<(), DisplayError> {
    if let &[register, value] = bytes {
        return header(0x15, register, value);
    }
    for chunk in bytes.chunks(4) {
        if !wait(DSI + 0x74, 1 << 3, 0, 35) {
            return Err(DisplayError::Link);
        }
        let mut word = [0; 4];
        word[..chunk.len()].copy_from_slice(chunk);
        write(DSI + 0x70, u32::from_le_bytes(word));
    }
    header(0x39, bytes.len() as u8, 0)
}

fn sdram() -> Result<(), DisplayError> {
    for (port, pins) in [
        (2, 0x0001),
        (3, 0xC703),
        (4, 0xFF83),
        (5, 0xF83F),
        (6, 0x8133),
        (7, 0xFF0C),
        (8, 0x06FF),
    ] {
        for pin in 0..16 {
            if pins & (1 << pin) != 0 {
                gpio(port, pin, 2, 12, false, 1);
            }
        }
    }
    write(FMC, 0x19E4); // 8 column, 12 row, 4 banks, x32, CAS 3, HCLK /2, read burst.
    write(FMC + 8, 0x0111_6361); // 2,7,4,7,2,2,2 cycles at 84 MHz.
    for command in [0x11, 0x12, 0xF3, 0x46014] {
        write(FMC + 0x10, command);
        if !wait(FMC + 0x18, 1 << 5, 0, 50) {
            return Err(DisplayError::Sdram);
        }
        if command == 0x11 {
            delay(1);
        }
    }
    write(FMC + 0x14, 1292 << 1); // floor(84 MHz * 64 ms / 4096) - 20.
    write(PICTURE, 0xA55A_5AA5);
    write(PICTURE + 0xFF_FFFC, 0x5AA5_A55A);
    if read(PICTURE) != 0xA55A_5AA5 || read(PICTURE + 0xFF_FFFC) != 0x5AA5_A55A {
        return Err(DisplayError::Sdram);
    }
    // Whatever another program left here, it goes before the glass shows anything.
    for address in (PICTURE..PICTURE + 0x100_0000).step_by(4) {
        write(address, 0);
    }
    Ok(())
}
