.section .text.start,"ax",@progbits
.global _start
_start:
    csrw mie, zero
    csrci mstatus, 8
    csrr t0, mhartid
    bnez t0, .Lpark

    .option push
    .option norelax
    la gp, __global_pointer$
    .option pop
    la t0, trap
    csrw mtvec, t0

    // Everything above the loaded program is disposable, including both SRAM banks
    // and the accelerator's SRAM. The stack is inside this range and is set last.
    la t0, __wipe_start
    li t1, 0x80800000
.Lwipe:
    sd zero, 0(t0)
    addi t0, t0, 8
    bltu t0, t1, .Lwipe
    fence rw, rw
    la sp, __stack_end
    tail program

.Lpark:
    wfi
    j .Lpark

.balign 4
trap:
    li t0, 0x50440030
    li t1, 1
    sw t1, 0(t0)
    j .Lpark
