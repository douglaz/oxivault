ENTRY(_start)

MEMORY {
    SRAM (rwx) : ORIGIN = 0x80000000, LENGTH = 6M
}

SECTIONS {
    .text : {
        KEEP(*(.text.start))
        *(.text .text.*)
    } > SRAM
    .rodata : { *(.srodata .srodata.* .rodata .rodata.*) } > SRAM
    .data : {
        *(.sdata .sdata.* .data .data.*)
        . = ALIGN(8);
        __wipe_start = .;
    } > SRAM
    .bss (NOLOAD) : {
        *(.sbss .sbss.* .bss .bss.*)
        . = ALIGN(16);
        __variables_end = .;
    } > SRAM
    /* One picture of the camera. What the program copies past the cache for each page ends before it. */
    .picture (NOLOAD) : ALIGN(16) { __picture = .; . += 640 * 480 * 2; } > SRAM
    __global_pointer$ = ADDR(.data) + 0x800;
    __stack_end = ORIGIN(SRAM) + LENGTH(SRAM);
    ASSERT(. < __stack_end - 0x10000, "trial needs 64 KiB for the stack")
    /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
