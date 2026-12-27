/* The memory of the Coldcard Q, as this firmware uses it.

   An image begins with the table of vectors. Its header is at 0x3f80, where the image tool writes it,
   and the code comes after the header. The stack is at the lowest address, so that one which grows too
   large leaves the memory, and the chip stops with a fault. The three inner memories follow each other
   without a gap. The boot program wants its buffers in the first one, and keeps the last 8 KB of the third
   for its own stack. All variables are in the first one too, but for the large buffers of the signer. */

MEMORY
{
    VECTORS : ORIGIN = 0x08020000, LENGTH = 0x3f80
    FLASH   : ORIGIN = 0x08024000, LENGTH = 0x160000 - 0x4000
    STACK   : ORIGIN = 0x20000000, LENGTH = 64K
    RAM     : ORIGIN = 0x20010000, LENGTH = 128K
    UPPER   : ORIGIN = 0x20030000, LENGTH = 440K
}

/* What is wiped at every start and end. */
__inner_start = ORIGIN(STACK);
__inner_end = ORIGIN(UPPER) + LENGTH(UPPER);
ASSERT(__inner_end == 0x2009e000, "the boot program's memory")

__stack_end = ORIGIN(STACK) + LENGTH(STACK);

ENTRY(oxivault_start)
EXTERN(VECTORS)

SECTIONS
{
    .vectors : { KEEP(*(.vectors)) } > VECTORS
    .text : { *(.text .text.*) } > FLASH
    .rodata : ALIGN(4) { *(.rodata .rodata.*) . = ALIGN(4); } > FLASH
    .data : ALIGN(4)
    {
        __data_start = .;
        *(.data .data.*)
        . = ALIGN(4);
        __data_end = .;
    } > RAM AT > FLASH
    __data_load = LOADADDR(.data);
    /* The variable UPPER in ../firmware/src/signer.rs. */
    .upper (NOLOAD) : ALIGN(4) { *(.bss.*5UPPER*) . = ALIGN(4); } > UPPER
    .bss (NOLOAD) : ALIGN(4) { *(.bss .bss.* COMMON) . = ALIGN(4); __bss_end = .; } > RAM
    /DISCARD/ : { *(.ARM.exidx .ARM.exidx.* .ARM.extab .ARM.extab.*) }
}
