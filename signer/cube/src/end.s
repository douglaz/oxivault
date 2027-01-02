.section .text.end,"ax",@progbits
// write_back(from, to): reads each word through the cache, and writes it to the same place past the cache.
.global write_back
write_back:
    li t0, 0x40000000
    sub t0, a0, t0
.Lback:
    ld t1, 0(a0)
    sd t1, 0(t0)
    addi a0, a0, 8
    addi t0, t0, 8
    bltu a0, a1, .Lback
    fence rw, rw
    ret

.global wipe_and_go_on
wipe_and_go_on:
    csrci mstatus, 8
    la t0, __wipe_start
    li t1, 0x80600000
.Lforget:
    sd zero, 0(t0)
    addi t0, t0, 8
    bltu t0, t1, .Lforget
    fence rw, rw

    // The same past the cache, because the zeros above may never leave it. This comes second: what the cache still
    // writes back later is zeros too.
    la t0, __wipe_start
    li t2, 0x40000000
    sub t0, t0, t2
    sub t1, t1, t2
.Lbehind:
    sd zero, 0(t0)
    addi t0, t0, 8
    bltu t0, t1, .Lbehind
    fence rw, rw
    la sp, __stack_end
    li ra, 0
    li t0, 0
    li t1, 0
    li t2, 0
    li s0, 0
    li s1, 0
    li a1, 0
    li a2, 0
    li a3, 0
    li a4, 0
    li a5, 0
    li a6, 0
    li a7, 0
    li s2, 0
    li s3, 0
    li s4, 0
    li s5, 0
    li s6, 0
    li s7, 0
    li s8, 0
    li s9, 0
    li s10, 0
    li s11, 0
    li t3, 0
    li t4, 0
    li t5, 0
    li t6, 0
    jr a0

// For a trap: the same, and then the soft reset. First the camera's input loses its clock, and with it the camera,
// so that no picture comes behind the zeros.
.balign 4
.global wipe_and_restart
wipe_and_restart:
    li t0, 0x5044002c
    lw t1, 0(t0)
    andi t1, t1, -9
    sw t1, 0(t0)
    la a0, .Lrestart
    j wipe_and_go_on
.Lrestart:
    li t0, 0x50440030
    li t1, 1
    sw t1, 0(t0)
.Lasleep:
    wfi
    j .Lasleep
