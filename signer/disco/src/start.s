.syntax unified
.thumb

.section .vectors, "a"
.word _stack
.word Reset
.rept 13
.word Crash
.endr
.word Tick
.rept 71
.word Crash
.endr
.word ScannerByte
.rept 24
.word Crash
.endr

.section .text.Reset, "ax"
.global Reset
.thumb_func
Reset:
    cpsid i
    ldr r0, =0xE000ED08
    ldr r1, =0x08000000
    str r1, [r0]                 /* VTOR */
    ldr r0, =0x40023C00
    movw r1, #0x705
    str r1, [r0]                 /* ACR: 5 wait states, caches and prefetch, before the flash interface is denied */
    dsb
    isb

    ldr r0, =0xE000ED88
    ldr r1, [r0]
    orr r1, r1, #0xF00000
    str r1, [r0]                 /* CPACR: registers for fractions, which the compiler may use for anything */
    dsb
    isb

    /* No stack contents are live yet. Never clear through a Rust stack frame. */
    ldr r0, =0x10000000
    ldr r1, =_stack
    movs r2, #0
1:  str r2, [r0], #4
    cmp r0, r1
    bne 1b
    ldr r0, =0x20000000
    ldr r1, =0x20050000
2:  str r2, [r0], #4
    cmp r0, r1
    bne 2b

    ldr r0, =0x10000000
    vldmia r0!, {s0-s31}

    ldr r0, =_data
    ldr r1, =_edata
    ldr r2, =_sidata
3:  cmp r0, r1
    beq 4f
    ldr r3, [r2], #4
    str r3, [r0], #4
    b 3b
4:  b start

/* Start over on a fresh stack. Even a fault during stacking leaves the watchdog running. */
.section .text.Crash, "ax"
.thumb_func
Crash:
    cpsid i
    ldr r0, =0xE000EF34
    ldr r1, [r0]
    bic r1, r1, #1
    str r1, [r0]                 /* FPCCR: forget the registers that the chip still owes the old stack */
    ldr sp, =_stack
    b crash
