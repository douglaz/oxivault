//! The first instructions after the boot program, and the last after a fault.

use crate::leave::restart;
use crate::reg::{interrupts_off, SYST_CSR, SYST_CVR, SYST_RVR, VTOR};
use crate::time::Time;

/// Starts at the first word of an image: the end of the stack, and where to begin.
#[repr(C)]
pub struct Vectors {
    stack: unsafe extern "C" fn(),
    start: unsafe extern "C" fn() -> !,
    faults: [unsafe extern "C" fn() -> !; 14],
}

extern "C" {
    /// Not a function, but the end of the stack, from `link.x`.
    fn __stack_end();
}

#[no_mangle]
#[link_section = ".vectors"]
pub static VECTORS: Vectors = Vectors {
    stack: __stack_end,
    start,
    faults: [fault; 14],
};

/// Interrupts are never used, so whatever comes here is a mistake of the program. The stack may be used up,
/// so this takes nothing from it before all of the memory is wiped. The chip may still owe the stack the
/// registers for fractions (DDI 0403, B1.5.7). It would pay with the first use of one, in `wipe`, and a
/// second fault here stops it for good. So its note of that goes first: bit 0 of FPCCR.
#[unsafe(naked)]
unsafe extern "C" fn fault() -> ! {
    core::arch::naked_asm!(
        "ldr r0, =0xe000ef34",
        "ldr r1, [r0]",
        "bic r1, r1, #1",
        "str r1, [r0]",
        "dsb",
        "ldr r0, ={reset}",
        "b {wipe}",
        reset = sym restart,
        wipe = sym wipe,
    )
}

/// Wipes the inner memory and the registers, and goes on with an empty stack. Only the boot program's part
/// at the end of the memory stays as it is.
///
/// # Safety
///
/// No variable of the program has its value after this, and none may be used.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn wipe(then: extern "C" fn() -> !) -> ! {
    core::arch::naked_asm!(
        "cpsid i",
        "mov lr, r0",
        "ldr r0, =__inner_start",
        "ldr r1, =__inner_end",
        "movs r2, #0",
        "movs r3, #0",
        "movs r4, #0",
        "movs r5, #0",
        "1: stmia r0!, {{r2-r5}}",
        "cmp r0, r1",
        "blo 1b",
        // The registers for fractions get zeros from the memory.
        "ldr r0, =__inner_start",
        "vldmia r0!, {{s0-s31}}",
        "ldr r0, =__stack_end",
        "msr msp, r0",
        "mov r0, r2",
        "mov r1, r2",
        "mov r6, r2",
        "mov r7, r2",
        "mov r8, r2",
        "mov r9, r2",
        "mov r10, r2",
        "mov r11, r2",
        "mov r12, r2",
        "dsb",
        "bx lr",
    )
}

/// Wipes the inner memory, because the program before this one may have stopped anywhere. Then it puts the
/// variables that have a value into their places, and the others are zero. The chip needs leave to use its
/// registers for fractions, which the compiler may use for anything.
#[unsafe(naked)]
unsafe extern "C" fn start() -> ! {
    core::arch::naked_asm!(
        "cpsid i",
        "ldr r0, =__stack_end",
        "msr msp, r0",
        "movs r0, #0",
        "msr control, r0",
        "ldr r0, =0xe000ed88",
        "ldr r1, [r0]",
        "orr r1, r1, #0xf00000",
        "str r1, [r0]",
        "dsb",
        "isb",
        // From here on `wipe` is the same thing, with the rest of the start behind it.
        "ldr r0, ={rest}",
        "b {wipe}",
        rest = sym rest,
        wipe = sym wipe,
    )
}

#[unsafe(naked)]
extern "C" fn rest() -> ! {
    core::arch::naked_asm!(
        "ldr r0, =__data_start",
        "ldr r1, =__data_end",
        "ldr r2, =__data_load",
        "1: cmp r0, r1",
        "bhs 2f",
        "ldr r3, [r2], #4",
        "str r3, [r0], #4",
        "b 1b",
        "2: bl oxivault_start",
        "udf #0",
    )
}

/// The boot program leaves its own table of faults, and maybe interrupts.
pub(crate) fn settle() {
    for i in 0..3 {
        for register in interrupts_off(i) {
            register.write(u32::MAX);
        }
    }
    VTOR.write(&raw const VECTORS as u32);
}

/// Lets the system timer count milliseconds, without interrupts. The boot program waits by it when it
/// talks to its secure elements, and waits for ever if it stands still.
pub(crate) fn tick(time: &Time) {
    SYST_CSR.write(0);
    SYST_RVR.write(1000 * time.cycles() - 1);
    SYST_CVR.write(0);
    // The clock of the core, and on.
    SYST_CSR.write(1 << 2 | 1);
}

/// The image tool has written the date 4 bytes after the start of the header.
pub(crate) fn own_date() -> [u8; 8] {
    const DATE: *const [u8; 8] = (0x0802_0000 + 0x3f80 + 4) as *const [u8; 8];
    // SAFETY: this is in the flash, in a part of the image that the linker leaves free, and nothing
    // changes it while this program runs. The compiler does not know its value.
    unsafe { DATE.read_volatile() }
}
