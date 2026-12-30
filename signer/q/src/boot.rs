//! The calls to the boot program: the PIN, the installation, and switching off. After
//! `catcard-callgate`, cut down.
//!
//! The boot program is behind a wall of the chip, with a single door. The address of the door is in a
//! table at the start of the flash.

/// A PIN call takes this structure of 70 words. The numbers are places of its fields.
const ATTEMPT: usize = 70;
const MAGIC: usize = 0;
const PIN: usize = 2;
const PIN_LENGTH: usize = 10;
const LEFT: usize = 14;
const STATE: usize = 15;
const CHANGE: usize = 25;
const NEW_PIN: usize = 35;
const NEW_PIN_LENGTH: usize = 43;
const SECRET: usize = 44;

const MAGIC_VALUE: u32 = 0x2eaf_6312;
const RIGHT: u32 = 1;
const BLANK: u32 = 2;
/// What a call shall change.
const THE_PIN: u32 = 1;
const FIRMWARE: u32 = 0x40;

/// Methods of the boot program, and what they do with the PIN.
const PIN_CALL: u32 = 18;
const SETUP: u32 = 0;
const LOGIN: u32 = 2;
const SET: u32 = 3;
const INSTALL: u32 = 7;

/// The answer to a wrong PIN.
pub const WRONG: i32 = -112;

/// What the boot program says about the PIN.
#[derive(Clone, Copy)]
pub struct Pin {
    /// How many attempts are left.
    pub left: u32,
    /// Nobody has set a PIN yet.
    pub blank: bool,
}

/// The only way to these calls. There is one of it, and the normal part never gets it.
pub struct Boot {
    attempt: [u32; ATTEMPT],
}

impl Boot {
    pub(crate) fn new() -> Self {
        Boot {
            attempt: [0; ATTEMPT],
        }
    }

    /// Asks how many attempts are left. This uses none. An error is the boot program's number.
    pub fn ask(&mut self) -> Result<Pin, i32> {
        self.setup(&[0; 32], 0)
    }

    /// Tries a PIN.
    pub fn login(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32> {
        self.setup(pin, length)?;
        answer(call(PIN_CALL, &mut self.attempt, LOGIN))?;
        if self.attempt[STATE] & RIGHT == 0 {
            return Err(WRONG);
        }
        Ok(())
    }

    /// Sets the first PIN of a device that has none.
    pub fn set_first(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32> {
        self.setup(&[0; 32], 0)?;
        self.put(NEW_PIN, pin);
        self.attempt[NEW_PIN_LENGTH] = length as u32;
        self.attempt[CHANGE] = THE_PIN;
        answer(call(PIN_CALL, &mut self.attempt, SET))
    }

    /// Installs the image at this place of the outer memory, counted from its start and not an address.
    /// It returns only if the boot program refuses.
    pub fn install(&mut self, start: u32, length: u32) -> i32 {
        let end = start.checked_add(length);
        assert!(end.is_some_and(|end| end as usize <= 4 * crate::memory::WORDS));
        self.attempt[SECRET] = start;
        self.attempt[SECRET + 1] = length;
        self.attempt[CHANGE] = FIRMWARE;
        call(PIN_CALL, &mut self.attempt, INSTALL)
    }

    /// Forgets the PIN and the proof of a login.
    pub fn forget(&mut self) {
        for word in &mut self.attempt {
            *word = 0;
        }
        core::hint::black_box(&mut self.attempt);
    }

    fn setup(&mut self, pin: &[u8; 32], length: usize) -> Result<Pin, i32> {
        self.forget();
        self.attempt[MAGIC] = MAGIC_VALUE;
        self.put(PIN, pin);
        self.attempt[PIN_LENGTH] = length as u32;
        answer(call(PIN_CALL, &mut self.attempt, SETUP))?;
        Ok(Pin {
            left: self.attempt[LEFT],
            blank: self.attempt[STATE] & BLANK != 0,
        })
    }

    fn put(&mut self, field: usize, pin: &[u8; 32]) {
        for (i, &byte) in pin.iter().enumerate() {
            let word = &mut self.attempt[field + i / 4];
            let shift = 8 * (i % 4);
            *word = *word & !(0xff << shift) | (byte as u32) << shift;
        }
    }
}

fn answer(number: i32) -> Result<(), i32> {
    if number == 0 {
        Ok(())
    } else {
        Err(number)
    }
}

/// Has the boot program cut the power, which works on batteries. It wipes the memory once more.
#[cfg(not(feature = "mk4"))]
pub(crate) fn power_off() {
    const LEAVE: u32 = 3;
    const SWITCH_OFF: u32 = 3;
    call(LEAVE, &mut [0; 1], SWITCH_OFF);
}

/// Where the door is, if this is a boot program as we know it.
fn door() -> Option<u32> {
    const TABLE: *const u32 = 0x0800_0040 as *const u32;
    // SAFETY: this is a word in the flash, aligned, and nothing changes it while this program runs.
    let door = unsafe { TABLE.read_volatile() };
    ((0x0800_0000..0x0802_0000).contains(&door) && door & 0xff == 0x05).then_some(door)
}

/// Calls the boot program. Without one, the answer is the error that it has for an unknown call.
#[inline(never)]
fn call(method: u32, words: &mut [u32], value: u32) -> i32 {
    let Some(door) = door() else {
        return -1;
    };
    let mut answer = method;
    // SAFETY: this is how the boot program wants to be called: the method, a buffer in the first inner
    // memory, its length in bytes and a value in r0 to r3, with interrupts off, which they always are
    // here. It works on its own stack behind `RAM` (`link.x`), writes only to the buffer, and changes
    // r9 and r10 beside the registers that any C function may change.
    unsafe {
        core::arch::asm!(
            "push {{r9, r10}}",
            "blx {door}",
            "pop {{r9, r10}}",
            door = in(reg) door,
            inout("r0") answer,
            inout("r1") words.as_mut_ptr() => _,
            inout("r2") 4 * words.len() => _,
            inout("r3") value => _,
            out("r4") _,
            out("r12") _,
            out("lr") _,
            out("d0") _,
            out("d1") _,
            out("d2") _,
            out("d3") _,
            out("d4") _,
            out("d5") _,
            out("d6") _,
            out("d7") _,
        );
    }
    answer as i32
}
