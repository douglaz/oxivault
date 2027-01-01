//! The camera: an OV7740 behind the digital video port. It has power and a clock only between [`Camera::open`] and
//! the end of what that gives.
//!
//! Registers of the port: Canaan, kendryte-standalone-sdk, dvp.h. Of the sensor: OmniVision, OV7740 data sheet
//! 1.21, tables 7-1 and 8-4. Pins: Sipeed, schematic of the Maix Cube 2757.
//!
//! The panel and the camera have data pins of their own, and one bit of the chip (`spi_dvp_data_enable`) that
//! lets both of them through. They take turns all the same: [`Camera::take`] returns when a picture is complete
//! and nothing more comes, and the caller draws only then.

use crate::{
    Deadline, SYSCTL, change, i2c_open, i2c_ready, i2c_reply, pin, pll0_hz, read, wait, write,
};

pub(crate) const DVP: usize = 0x5043_0000;
/// The sensor hangs on a bus of its own.
pub(crate) const WIRES: usize = 0x502a_0000;

/// A picture has so many dots in a row, and so many rows.
pub const WIDTH: usize = 640;
pub const HEIGHT: usize = 480;

/// The longest time without a picture, in milliseconds. The sensor sends 30 or 60 of them in a second.
const SILENCE: u32 = 200;

const CONFIG: usize = 0;
const SENSOR: usize = 0x10;
const STATE: usize = 0x20;
const ADDRESS: usize = 0x28;

/// In `SENSOR`.
const CLOCK: u32 = 1 << 8;
const AWAKE: u32 = 1 << 16;
const STANDBY: u32 = 1 << 24;

/// In `STATE`. The bit above each of them says that it is written.
const BEGAN: u32 = 1;
const ENDED: u32 = 1 << 8;
const TAKE: u32 = 1 << 16;

unsafe extern "C" {
    /// The memory of one picture, in link.x. The port writes past the cache, and so the program reads there.
    static __picture: u64;
}

pub struct Camera(());

impl Camera {
    /// Nothing if no such sensor answers.
    pub fn open() -> Option<Self> {
        clocks(true);
        for (pad, function) in [(40, 131), (41, 130)] {
            pin(pad, function, 0x0099_1000);
        }
        for (pad, function) in [(42, 133), (44, 134), (46, 132)] {
            pin(pad, function, 0x1f00);
        }
        for (pad, function) in [(43, 135), (45, 136), (47, 137)] {
            pin(pad, function, 0x0090_0000);
        }
        let camera = Camera(());
        // The sensor wants 6 to 27 MHz. The port runs at APB1, and halves that.
        let port = pll0_hz() / 2 / (((read(SYSCTL, 0x20) >> 6) & 7) + 1);
        let divider = port.div_ceil(2 * 20_000_000) - 1;
        write(DVP, SENSOR, STANDBY | CLOCK | divider);
        wait(2);
        write(DVP, SENSOR, CLOCK | divider);
        wait(2);
        write(DVP, SENSOR, AWAKE | CLOCK | divider);
        wait(20);
        i2c_open(WIRES, 0x21, 24);
        // OmniVision, and a 77xx.
        if [0x1c, 0x1d, 0x0a].map(sensor_reads) != [Some(0x7f), Some(0xa2), Some(0x77)] {
            return None;
        }
        // All registers as in the sheet: 640 x 480, with its own care for the light.
        sensor_takes(0x12, 0x80)?;
        wait(5);
        // Brightness and colour, not the raw dots.
        sensor_takes(0x12, 0x10)?;
        // Half a turn, so that the picture stands on the glass as with other firmware of this board.
        sensor_takes(0x0c, 0xc2)?;
        // What comes has brightness and colour. What goes to the memory are dots for a display, 32 at once.
        let size = (WIDTH as u32 / 32) << 12 | (HEIGHT as u32) << 20;
        write(DVP, CONFIG, 1 << 3 | 1 << 8 | 1 << 9 | size);
        write(DVP, 0x1c, 3);
        write(DVP, ADDRESS, past(0) as u32);
        Some(camera)
    }

    /// Waits for the next whole picture, and calls `meanwhile` all the time. False if the camera is silent.
    pub fn take(&mut self, mut meanwhile: impl FnMut()) -> bool {
        let mut comes = |what| {
            let deadline = Deadline::after(SILENCE);
            while deadline.pending() {
                if read(DVP, STATE) & what != 0 {
                    return true;
                }
                meanwhile();
            }
            false
        };
        write(DVP, STATE, (BEGAN | ENDED) * 3);
        if !comes(BEGAN) {
            return false;
        }
        write(DVP, STATE, (BEGAN | TAKE) * 3);
        let whole = comes(ENDED);
        write(DVP, STATE, TAKE << 1);
        whole
    }

    /// How bright this dot is.
    #[inline]
    pub fn dot(&self, x: usize, y: usize) -> u8 {
        assert!(x < WIDTH && y < HEIGHT);
        // The first of two dots is the upper half of their word, and green says how bright a dot is.
        let at = past((y * WIDTH + (x ^ 1)) * 2).cast::<u16>();
        // SAFETY: the assertion keeps the address in the memory of the picture, and it is a multiple of 2.
        (unsafe { at.read_volatile() } >> 3) as u8 & 0xfc
    }

    /// How bright the dots from `left` on in this row are, four at once.
    pub fn row(&self, y: usize, left: usize, dots: &mut [u8]) {
        let (fours, rest) = dots.as_chunks_mut::<4>();
        assert!(y < HEIGHT && left + 4 * fours.len() <= WIDTH);
        assert!(left.is_multiple_of(4) && rest.is_empty());
        for (i, four) in fours.iter_mut().enumerate() {
            // SAFETY: the assertion keeps the address in the memory of the picture, and it is a multiple of 8.
            let word = unsafe { past((y * WIDTH + left + 4 * i) * 2).read_volatile() };
            let bytes = (word >> 3 & 0x00fc_00fc_00fc_00fc).to_le_bytes();
            *four = [bytes[2], bytes[0], bytes[6], bytes[4]];
        }
    }
}

impl Drop for Camera {
    /// Switches the camera off and wipes its picture.
    fn drop(&mut self) {
        camera_off();
        for at in (0..WIDTH * HEIGHT * 2).step_by(8) {
            // SAFETY: a multiple of 8 in the memory of the picture, which the port without its clock leaves alone.
            unsafe { past(at).write_volatile(0) }
        }
    }
}

/// So that it has neither a clock nor power for its pictures. The chip starts with the sensor half awake.
pub fn camera_off() {
    clocks(true);
    pin(44, 134, 0x1f00);
    write(DVP, STATE, TAKE << 1);
    write(DVP, SENSOR, STANDBY);
    clocks(false);
}

fn clocks(on: bool) {
    let both = 1 << 3 | 1 << 15;
    change(SYSCTL, 0x2c, both, if on { both } else { 0 });
}

#[inline]
fn past(offset: usize) -> *mut u64 {
    ((&raw const __picture) as usize - 0x4000_0000 + offset) as *mut u64
}

/// The wires of the sensor know no second start: a stop is between the number of the register and its value.
fn sensor_reads(register: u32) -> Option<u8> {
    write(WIRES, 0x10, 0x200 | register);
    write(WIRES, 0x10, 0x300);
    i2c_reply(WIRES)
}

fn sensor_takes(register: u32, value: u32) -> Option<()> {
    write(WIRES, 0x10, register);
    write(WIRES, 0x10, 0x200 | value);
    i2c_ready(WIRES, |state| state & 0x24 == 4)
}
