use crate::{
    SPI0, SYSCTL, change, feed, gpio, output, pin, read, retry, spi_clock, spi_init, wait, write,
};

#[cfg(feature = "signer")]
mod row;

const WIDTH: u16 = 240;
const HEIGHT: u16 = 240;
const FONT: &[u8] = include_bytes!("../../screen/font/body.bin");
const DC: u32 = 9;
const RESET: u32 = 10;
const BACKLIGHT: u32 = 11;

pub struct Display {
    speed: u32,
}

impl Display {
    pub fn open() -> Option<Self> {
        pin(36, 15, 0x1f00);
        pin(39, 17, 0x1f00);
        output(38, DC, false);
        output(37, RESET, false);
        output(32, BACKLIGHT, false);
        change(SYSCTL, 0x54, 0, 1 << 10);
        wait(10);
        gpio(RESET, true);
        wait(120);
        let speed = spi_clock(SPI0).div_ceil(15_000_000).next_multiple_of(2);
        let mut lcd = Self { speed };
        lcd.command(0x01, &[])?;
        wait(130);
        lcd.command(0x11, &[])?;
        wait(130);
        lcd.command(0x3a, &[0x55])?;
        lcd.command(0x36, &[0x60])?;
        lcd.command(0x21, &[])?;
        lcd.command(0x13, &[])?;
        lcd.command(0x29, &[])?;
        gpio(BACKLIGHT, true);
        Some(lcd)
    }

    fn transfer(&self, data: bool, bits: u32, words: impl IntoIterator<Item = u32>) -> Option<()> {
        gpio(DC, data);
        spi_init(SPI0, self.speed, bits, 3);
        write(SPI0, 8, 1);
        write(SPI0, 0x10, 8);
        for word in words {
            if !retry(|| read(SPI0, 0x28) & 2 != 0) {
                return None;
            }
            write(SPI0, 0x60, word);
        }
        let finished = retry(|| read(SPI0, 0x28) & 5 == 4);
        write(SPI0, 0x10, 0);
        write(SPI0, 8, 0);
        finished.then_some(())
    }

    fn command(&mut self, command: u8, bytes: &[u8]) -> Option<()> {
        self.transfer(false, 8, [u32::from(command)])?;
        if !bytes.is_empty() {
            self.transfer(true, 8, bytes.iter().copied().map(u32::from))?;
        }
        Some(())
    }

    fn window(&mut self, x: u16, y: u16, width: u16, height: u16) -> Option<()> {
        let x_end = x.checked_add(width)?.checked_sub(1)?;
        let y_end = y.checked_add(height)?.checked_sub(1)?;
        if x_end >= WIDTH || y_end >= HEIGHT || width == 0 || height == 0 {
            return None;
        }
        let [x_hi, x_lo] = x.to_be_bytes();
        let [y_hi, y_lo] = y.to_be_bytes();
        let [xe_hi, xe_lo] = x_end.to_be_bytes();
        let [ye_hi, ye_lo] = y_end.to_be_bytes();
        self.command(0x2a, &[x_hi, x_lo, xe_hi, xe_lo])?;
        self.command(0x2b, &[y_hi, y_lo, ye_hi, ye_lo])?;
        self.command(0x2c, &[])
    }

    pub fn fill(&mut self, x: u16, y: u16, w: u16, h: u16, color: u16) -> Option<()> {
        self.window(x, y, w, h)?;
        let pixels = u32::from(w) * u32::from(h);
        if pixels.is_multiple_of(2) {
            let pair = (u32::from(color) << 16) | u32::from(color);
            self.transfer(true, 32, core::iter::repeat_n(pair, (pixels / 2) as usize))?;
        } else {
            self.transfer(
                true,
                16,
                core::iter::repeat_n(u32::from(color), pixels as usize),
            )?;
        }
        feed();
        Some(())
    }

    pub fn text(
        &mut self,
        x: u16,
        y: u16,
        bytes: &[u8],
        color: u16,
        background: u16,
    ) -> Option<()> {
        for (index, letter) in bytes.iter().copied().take(27).enumerate() {
            let ascii = if (32..=126).contains(&letter) {
                letter
            } else {
                b'?'
            };
            let start = usize::from(ascii - 32) * 64;
            self.window(x + index as u16 * 8, y, 8, 16)?;
            let pixels = (0..128).map(|pixel| {
                let row = pixel / 8;
                let col = pixel % 8;
                let bits = u16::from_be_bytes([FONT[start + row * 4], FONT[start + row * 4 + 1]]);
                u32::from(if bits & (0x8000 >> (col * 2)) != 0 {
                    color
                } else {
                    background
                })
            });
            self.transfer(true, 16, pixels)?;
        }
        feed();
        Some(())
    }

    pub fn clear(&mut self, color: u16) -> Option<()> {
        self.fill(0, 0, WIDTH, HEIGHT, color)
    }
}
