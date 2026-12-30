//! The registers of the STM32L4S5 that this crate uses, and no others. The numbers are from ST's
//! reference manual RM0432, and those of the core from ARM's DDI 0403.

use crate::time::Time;

/// The address of a register. Only this file can make one.
#[derive(Clone, Copy)]
pub(crate) struct Reg(u32);

impl Reg {
    pub(crate) fn read(self) -> u32 {
        // SAFETY: all addresses are those of registers, which this file lists. They are aligned, and no
        // memory of Rust is there. No register here starts a DMA transfer, so none changes such memory.
        unsafe { core::ptr::read_volatile(self.0 as *const u32) }
    }

    pub(crate) fn write(self, value: u32) {
        // SAFETY: as in `read`.
        unsafe { core::ptr::write_volatile(self.0 as *mut u32, value) }
    }

    /// Writes only the lowest byte of the register. The data register of the SPI needs it.
    pub(crate) fn write_byte(self, value: u8) {
        // SAFETY: as in `read`. A byte is always aligned.
        unsafe { core::ptr::write_volatile(self.0 as *mut u8, value) }
    }

    /// Replaces the bits of `mask`.
    pub(crate) fn change(self, mask: u32, value: u32) {
        self.write(self.read() & !mask | value);
    }

    pub(crate) fn set(self, bits: u32) {
        self.change(0, bits);
    }

    /// Waits until the bits of `mask` have this value. Gives up after some microseconds.
    pub(crate) fn wait(self, time: &Time, mask: u32, value: u32, us: u32) -> bool {
        let mut limit = time.limit(us);
        loop {
            if self.read() & mask == value {
                return true;
            }
            if limit.over() {
                return false;
            }
        }
    }
}

const RCC: u32 = 0x4002_1000;
pub(crate) const RCC_CR: Reg = Reg(RCC);
pub(crate) const RCC_CFGR: Reg = Reg(RCC + 0x08);
pub(crate) const RCC_PLLCFGR: Reg = Reg(RCC + 0x0c);
pub(crate) const RCC_AHB2ENR: Reg = Reg(RCC + 0x4c);
pub(crate) const RCC_APB1ENR1: Reg = Reg(RCC + 0x58);
pub(crate) const RCC_APB2ENR: Reg = Reg(RCC + 0x60);
pub(crate) const RCC_CCIPR: Reg = Reg(RCC + 0x88);
pub(crate) const RCC_CSR: Reg = Reg(RCC + 0x94);
pub(crate) const RCC_CRRCR: Reg = Reg(RCC + 0x98);

const PWR: u32 = 0x4000_7000;
pub(crate) const PWR_CR1: Reg = Reg(PWR);
#[cfg(feature = "usb")]
pub(crate) const PWR_CR2: Reg = Reg(PWR + 0x04);

/// The first backup register of the clock.
pub(crate) const RTC_BKP0R: Reg = Reg(0x4000_2850);

pub(crate) const IWDG_KR: Reg = Reg(0x4000_3000);
pub(crate) const IWDG_PR: Reg = Reg(0x4000_3004);
pub(crate) const IWDG_RLR: Reg = Reg(0x4000_3008);
pub(crate) const IWDG_SR: Reg = Reg(0x4000_300c);

const SPI1: u32 = 0x4001_3000;
pub(crate) const SPI_CR1: Reg = Reg(SPI1);
pub(crate) const SPI_CR2: Reg = Reg(SPI1 + 0x04);
pub(crate) const SPI_SR: Reg = Reg(SPI1 + 0x08);
pub(crate) const SPI_DR: Reg = Reg(SPI1 + 0x0c);

const RNG: u32 = 0x5006_0800;
pub(crate) const RNG_CR: Reg = Reg(RNG);
pub(crate) const RNG_SR: Reg = Reg(RNG + 0x04);
pub(crate) const RNG_DR: Reg = Reg(RNG + 0x08);

#[cfg(not(feature = "mk4"))]
mod scanner {
    use super::Reg;

    /// The serial line to the scanner.
    const USART2: u32 = 0x4000_4400;
    pub(crate) const USART_CR1: Reg = Reg(USART2);
    pub(crate) const USART_CR2: Reg = Reg(USART2 + 0x04);
    pub(crate) const USART_CR3: Reg = Reg(USART2 + 0x08);
    pub(crate) const USART_BRR: Reg = Reg(USART2 + 0x0c);
    pub(crate) const USART_ISR: Reg = Reg(USART2 + 0x1c);
    pub(crate) const USART_ICR: Reg = Reg(USART2 + 0x20);
    pub(crate) const USART_RDR: Reg = Reg(USART2 + 0x24);
    pub(crate) const USART_TDR: Reg = Reg(USART2 + 0x28);
}
#[cfg(not(feature = "mk4"))]
pub(crate) use scanner::*;

const SDMMC1: u32 = 0x5006_2400;
pub(crate) const SD_POWER: Reg = Reg(SDMMC1);
pub(crate) const SD_CLKCR: Reg = Reg(SDMMC1 + 0x04);
pub(crate) const SD_ARG: Reg = Reg(SDMMC1 + 0x08);
pub(crate) const SD_CMD: Reg = Reg(SDMMC1 + 0x0c);
pub(crate) const SD_RESP: [Reg; 4] = [
    Reg(SDMMC1 + 0x14),
    Reg(SDMMC1 + 0x18),
    Reg(SDMMC1 + 0x1c),
    Reg(SDMMC1 + 0x20),
];
pub(crate) const SD_DTIMER: Reg = Reg(SDMMC1 + 0x24);
pub(crate) const SD_DLEN: Reg = Reg(SDMMC1 + 0x28);
pub(crate) const SD_DCTRL: Reg = Reg(SDMMC1 + 0x2c);
pub(crate) const SD_STA: Reg = Reg(SDMMC1 + 0x34);
pub(crate) const SD_ICR: Reg = Reg(SDMMC1 + 0x38);
pub(crate) const SD_FIFO: Reg = Reg(SDMMC1 + 0x80);

/// The registers of the port A to E with this number, 0 to 4.
pub(crate) const fn port(number: usize, register: Port) -> Reg {
    assert!(number < 5);
    Reg(0x4800_0000 + 0x400 * number as u32 + register as u32)
}

#[derive(Clone, Copy)]
pub(crate) enum Port {
    Mode = 0x00,
    Type = 0x04,
    Speed = 0x08,
    Pull = 0x0c,
    Input = 0x10,
    Set = 0x18,
    LowFunctions = 0x20,
    HighFunctions = 0x24,
}

/// Of the core: the cycle counter, the vector table, reset, faults and interrupts.
pub(crate) const DWT_CTRL: Reg = Reg(0xe000_1000);
pub(crate) const DWT_CYCCNT: Reg = Reg(0xe000_1004);
pub(crate) const DEMCR: Reg = Reg(0xe000_edfc);
pub(crate) const VTOR: Reg = Reg(0xe000_ed08);
pub(crate) const AIRCR: Reg = Reg(0xe000_ed0c);
pub(crate) const SYST_CSR: Reg = Reg(0xe000_e010);
pub(crate) const SYST_RVR: Reg = Reg(0xe000_e014);
pub(crate) const SYST_CVR: Reg = Reg(0xe000_e018);

/// Switches the interrupts with the numbers 32 `i` to 32 `i` + 31 off, and forgets waiting ones.
pub(crate) const fn interrupts_off(i: usize) -> [Reg; 2] {
    assert!(i < 3);
    let at = 4 * i as u32;
    [Reg(0xe000_e180 + at), Reg(0xe000_e280 + at)]
}

#[cfg(feature = "usb")]
pub(crate) mod usb {
    use super::Reg;

    const OTG: u32 = 0x5000_0000;
    pub(crate) const GOTGCTL: Reg = Reg(OTG);
    pub(crate) const GAHBCFG: Reg = Reg(OTG + 0x08);
    pub(crate) const GUSBCFG: Reg = Reg(OTG + 0x0c);
    pub(crate) const GRSTCTL: Reg = Reg(OTG + 0x10);
    pub(crate) const GINTSTS: Reg = Reg(OTG + 0x14);
    pub(crate) const GINTMSK: Reg = Reg(OTG + 0x18);
    pub(crate) const GRXSTSP: Reg = Reg(OTG + 0x20);
    pub(crate) const GRXFSIZ: Reg = Reg(OTG + 0x24);
    pub(crate) const DIEPTXF0: Reg = Reg(OTG + 0x28);
    pub(crate) const GCCFG: Reg = Reg(OTG + 0x38);
    pub(crate) const DIEPTXF1: Reg = Reg(OTG + 0x104);
    pub(crate) const DCFG: Reg = Reg(OTG + 0x800);
    pub(crate) const DCTL: Reg = Reg(OTG + 0x804);
    pub(crate) const DAINTMSK: Reg = Reg(OTG + 0x81c);
    pub(crate) const PCGCCTL: Reg = Reg(OTG + 0xe00);

    /// The registers of the two endpoints, 0 and 1, towards the computer and from it.
    pub(crate) const DIEPCTL: [Reg; 2] = [Reg(OTG + 0x900), Reg(OTG + 0x920)];
    pub(crate) const DIEPINT: [Reg; 2] = [Reg(OTG + 0x908), Reg(OTG + 0x928)];
    pub(crate) const DIEPTSIZ: [Reg; 2] = [Reg(OTG + 0x910), Reg(OTG + 0x930)];
    pub(crate) const DTXFSTS: [Reg; 2] = [Reg(OTG + 0x918), Reg(OTG + 0x938)];
    pub(crate) const DOEPCTL: [Reg; 2] = [Reg(OTG + 0xb00), Reg(OTG + 0xb20)];
    pub(crate) const DOEPINT: [Reg; 2] = [Reg(OTG + 0xb08), Reg(OTG + 0xb28)];
    pub(crate) const DOEPTSIZ: [Reg; 2] = [Reg(OTG + 0xb10), Reg(OTG + 0xb30)];
    pub(crate) const FIFO: [Reg; 2] = [Reg(OTG + 0x1000), Reg(OTG + 0x2000)];
}
