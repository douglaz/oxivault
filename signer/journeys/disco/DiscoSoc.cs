using System;

using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.Memory;

namespace Antmicro.Renode.Peripherals.Miscellaneous
{
    public class DiscoSyscfg : IDoubleWordPeripheral, IKnownSize
    {
        public DiscoSyscfg(IMachine machine, MappedMemory flash, MappedMemory sram)
        {
            bus = machine.GetSystemBus(this);
            this.flash = flash;
            this.sram = sram;
        }

        public long Size => 0x400;

        public uint ReadDoubleWord(long offset)
        {
            if(offset >= 0 && offset <= 0x20 && (offset & 3) == 0)
            {
                return registers[offset / 4];
            }
            this.Log(LogLevel.Error, "Reserved SYSCFG read at 0x{0:X}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0)
            {
                var mode = value & 7;
                if(mode != 0 && mode != 3)
                {
                    this.Log(LogLevel.Error, "Unsupported SYSCFG memory mode {0}", mode);
                    return;
                }
                Remap(mode == 3);
            }
            else if(offset < 0 || offset > 0x20 || (offset & 3) != 0 || offset == 0x18)
            {
                this.Log(LogLevel.Error, "Reserved SYSCFG write at 0x{0:X}", offset);
                return;
            }
            registers[offset / 4] = value;
        }

        public void Reset()
        {
            Remap(false);
            Array.Clear(registers, 0, registers.Length);
        }

        private void Remap(bool ram)
        {
            if(ram == ramAtZero)
            {
                return;
            }
            bus.UnregisterFromAddress(0);
            if(ram)
            {
                bus.Register(sram, new BusRangeRegistration(0, 0x1C000));
            }
            else
            {
                bus.Register(flash, new BusPointRegistration(0));
            }
            ramAtZero = ram;
        }

        private readonly IBusController bus;
        private readonly MappedMemory flash;
        private readonly MappedMemory sram;
        private readonly uint[] registers = new uint[9];
        private bool ramAtZero;
    }

    public class DiscoDebug : IDoubleWordPeripheral, IKnownSize
    {
        public DiscoDebug(uint id)
        {
            this.id = id;
        }

        public long Size => 0x10;

        public uint ReadDoubleWord(long offset)
        {
            return offset == 0 ? id : registers[offset / 4 - 1];
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0)
            {
                this.Log(LogLevel.Error, "Write to read-only DBGMCU_IDCODE");
                return;
            }
            registers[offset / 4 - 1] = value;
        }

        public void Reset()
        {
            Array.Clear(registers, 0, registers.Length);
        }

        private readonly uint[] registers = new uint[3];
        private readonly uint id;
    }

    // RM0386 SDRAM bank 1. Validate commands in order before the display can scan out SDRAM.
    public class DiscoFmc : IDoubleWordPeripheral, IKnownSize
    {
        public long Size => 0x1C;
        public bool Ready { get; private set; }

        public uint ReadDoubleWord(long offset)
        {
            if((offset & 3) == 0 && offset >= 0 && offset < Size)
            {
                return registers[offset / 4];
            }
            this.Log(LogLevel.Error, "Reserved FMC read at 0x{0:X}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if((offset & 3) != 0 || offset < 0 || offset >= 0x18)
            {
                this.Log(LogLevel.Error, "Reserved FMC write at 0x{0:X}", offset);
                return;
            }
            registers[offset / 4] = value;
            if(offset == 0x10)
            {
                var mode = value & 7;
                if(mode == 1 && Ready)
                {
                    stage = 0;
                    Ready = false;
                }
                if((value & 0x18) == 0x10 && stage < Sequence.Length && mode == Sequence[stage])
                {
                    stage++;
                }
                else if(mode != 0)
                {
                    this.Log(LogLevel.Error, "SDRAM command 0x{0:X} at stage {1}", value, stage);
                    Ready = false;
                }
            }
            if(offset == 0x14)
            {
                var refresh = (value >> 1) & 0x1FFF;
                // ST BSP programs 0x569 for the board's 90 MHz SDRAM clock.
                Ready = stage == Sequence.Length && (refresh == 0x569 || refresh == 1292);
                if(!Ready)
                {
                    this.Log(LogLevel.Error, "SDRAM refresh 0x{0:X} at stage {1}", refresh, stage);
                }
            }
        }

        public void Reset()
        {
            Ready = false;
            stage = 0;
            Array.Clear(registers, 0, registers.Length);
        }

        private static readonly uint[] Sequence = { 1, 2, 3, 4 };
        private readonly uint[] registers = new uint[7];
        private int stage;
    }
}

namespace Antmicro.Renode.Peripherals.DMA
{
    // RM0386 DMA2D_CR.TCIE gates the IRQ. The underlying transfer engine
    // asserts its completion line even for transfers the firmware polls.
    public class DiscoDma2d : IDoubleWordPeripheral, IKnownSize, IGPIOReceiver
    {
        public DiscoDma2d(IMachine machine)
        {
            engine = new STM32DMA2D(machine);
            engine.IRQ.Connect(this, 0);
            InitializeConverter();
        }

        public long Size => engine.Size;
        public GPIO IRQ { get; } = new GPIO();

        public uint ReadDoubleWord(long offset)
        {
            return engine.ReadDoubleWord(offset);
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0)
            {
                completionInterrupt = (value & (1 << 9)) != 0;
            }
            engine.WriteDoubleWord(offset, value);
            UpdateInterrupt();
        }

        public void OnGPIO(int number, bool value)
        {
            completion = value;
            UpdateInterrupt();
        }

        public void Reset()
        {
            engine.Reset();
            InitializeConverter();
            completion = completionInterrupt = false;
            UpdateInterrupt();
        }

        private void InitializeConverter()
        {
            // Initialize the converter even when both formats stay at the reset value of ARGB8888.
            engine.WriteDoubleWord(0x34, 2);
            engine.WriteDoubleWord(0x34, 0);
        }

        private void UpdateInterrupt()
        {
            IRQ.Set(completionInterrupt && completion);
        }

        private readonly STM32DMA2D engine;
        private bool completion, completionInterrupt;
    }
}

namespace Antmicro.Renode.Peripherals.MTD
{
    // Block option/programming accesses from the trial even if its MPU is disabled.
    public class DiscoFlash : STM32F4_FlashController
    {
        public DiscoFlash(IMachine machine, MappedMemory flash) : base(machine, flash)
        {
        }

        public bool Trial { get; set; }
        public uint AccessControl { get; private set; }

        public override void WriteDoubleWord(long offset, uint value)
        {
            if(Trial && offset != 0)
            {
                this.Log(LogLevel.Error, "Forbidden trial flash register write at 0x{0:X}", offset);
                return;
            }
            if(offset == 0)
            {
                AccessControl = value;
            }
            base.WriteDoubleWord(offset, value);
        }
    }
}
