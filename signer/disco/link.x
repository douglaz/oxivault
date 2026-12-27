ENTRY(Reset)
MEMORY {
    FLASH (rx)  : ORIGIN = 0x08000000, LENGTH = 2M
    SRAM  (rwx) : ORIGIN = 0x20000000, LENGTH = 320K
    CCM   (rw)  : ORIGIN = 0x10000000, LENGTH = 64K
    /* Behind the picture. */
    OUTER (rw)  : ORIGIN = 0xC0100000, LENGTH = 15M
}
SECTIONS {
    .vectors : {
        KEEP(*(.vectors))
    } > FLASH
    .text : {
        *(.text .text.*)
        . = ALIGN(4);
    } > FLASH
    .rodata : {
        *(.rodata .rodata.*)
        . = ALIGN(4);
    } > FLASH
    .data : {
        _data = .;
        *(.data .data.*)
        . = ALIGN(4);
        _edata = .;
    } > SRAM AT> FLASH
    _sidata = LOADADDR(.data);
    /* The variable OUTER in ../specter/src/main.rs. */
    .outer (NOLOAD) : { *(.bss.*5OUTER*) . = ALIGN(4); } > OUTER
    .bss (NOLOAD) : {
        *(.bss .bss.* COMMON)
        . = ALIGN(4);
        _ebss = .;
    } > SRAM
    _stack = ORIGIN(CCM) + LENGTH(CCM);
    /DISCARD/ : { *(.ARM.exidx* .ARM.extab*) }
}
