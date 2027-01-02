using System;
using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.IRQControllers;

namespace Antmicro.Renode.Peripherals.Miscellaneous
{
    public sealed class CubeSysctl : IDoubleWordPeripheral, IKnownSize
    {
        public CubeSysctl(IMachine machine, CoreLevelInterruptor clint)
        {
            this.machine = machine;
            this.clint = clint;
            Reset();
        }

        public long Size => 0x70;
        public bool FlashXip => (registers[0x58 / 4] & (1u << 15)) != 0;

        public bool DisplayBus => (registers[0x54 / 4] & (1u << 10)) != 0;

        // The clocks of the camera's input and of the I2C that leads to the sensor.
        public bool CameraInput => (registers[0x2c / 4] & (1u << 3)) != 0;
        public bool CameraWires => (registers[0x2c / 4] & (1u << 15)) != 0;

        // The input of the camera runs at APB1.
        public ulong CameraRate => Aclk / (1 + ((registers[0x20 / 4] >> 6) & 7));

        public uint DmaRequest(int channel) =>
            (registers[(channel < 5 ? 0x64 : 0x68) / 4] >> ((channel % 5) * 6)) & 0x3f;

        public ulong WatchdogRate(int index) => (registers[0x2c / 4] & (1u << (24 + index))) == 0
            ? 0 : Crystal / (2 * (1 + ((registers[0x50 / 4] >> (8 * index)) & 255)));

        public event Action WatchdogClockChanged;

        public ulong SpiRate(int index, uint divider)
        {
            uint select = registers[0x20 / 4];
            ulong parent = index == 3 && (select & (1 << 12)) == 0 ? Crystal : PllRate(0);
            uint threshold = (registers[0x3c / 4] >> (8 * index)) & 255;
            uint prescaler = index < 3 && (registers[0x58 / 4] & (1 << (16 + index))) != 0
                ? 1 : 2 * (threshold + 1);
            if(divider < 2 || divider > 0xffff)
            {
                this.Log(LogLevel.Error, "SPI{0} divider out of range: {1}", index, divider);
                return 0;
            }
            if(parent == 0 || (registers[0x2c / 4] & (1u << (6 + index))) == 0)
            {
                this.Log(LogLevel.Error, "SPI{0} clock is disabled or unlocked", index);
                return 0;
            }
            // DW_apb_ssi BAUDR bit zero is hardwired low. Kboot writes 9 to SPI3.
            return parent / prescaler / (divider & ~1u);
        }

        public void Restart(uint cause)
        {
            pendingReset = cause;
            machine.RequestReset();
        }

        // The board loses its power. The memories keep what they had, for whoever searches them.
        public void SwitchOff()
        {
            this.Log(LogLevel.Info, "The power chip has switched off");
            PowerLost?.Invoke();
            foreach(var cpu in machine.SystemBus.GetCPUs())
            {
                cpu.IsHalted = true;
            }
        }

        public event Action PowerLost;

        public void Reset()
        {
            Array.Clear(registers, 0, registers.Length);
            registers[1] = Crystal;
            // ROM handoff inferred from the Canaan SDK and Linux K210 clock driver.
            registers[2] = 0x022ec7b0;
            registers[3] = registers[4] = 0x000ecfb0;
            registers[0x20 / 4] = 0x249;
            registers[0x28 / 4] = 0x3f;
            registers[0x2c / 4] = 0x0c180203;
            Array.Clear(lockAt, 0, lockAt.Length);
            UpdateTimer();
            WatchdogClockChanged?.Invoke();
            registers[0x60 / 4] = pendingReset;
            pendingReset = 2;
        }

        public uint ReadDoubleWord(long offset)
        {
            if(offset == 0x18)
            {
                uint lockStatus = 0;
                for(int n = 0; n < 3; n++)
                {
                    if(Locked(n))
                    {
                        lockStatus |= (n == 0 ? 3u : 1u) << (8 * n);
                    }
                }
                return lockStatus;
            }
            if(IsRegister(offset))
            {
                return registers[offset / 4];
            }
            this.Log(LogLevel.Error, "SYSCTL read at reserved offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0x30 && value == 1)
            {
                Restart(16);
                return;
            }
            if(offset == 0x60 && (value & ~0x1fu) == 0)
            {
                if((value & 1) != 0)
                {
                    registers[0x60 / 4] = 0;
                }
                return;
            }
            // Read-modify-write of PLL_LOCK echoes lock status and strobes slip clear.
            if(offset == 0x18 && (value & ~0x000f0f0fu) == 0)
            {
                return;
            }
            if(!IsRegister(offset) || Writable[offset / 4] == 0 || (value & ~Writable[offset / 4]) != 0)
            {
                this.Log(LogLevel.Error, "SYSCTL reserved write 0x{0:x} at offset 0x{1:x}", value, offset);
                return;
            }

            uint previous = registers[offset / 4];
            if(offset == 0x20 && ((~previous & value) & 0xf001) != 0 && PllRate(0) == 0)
            {
                this.Log(LogLevel.Error, "SYSCTL selected PLL0 before lock and output enable");
                return;
            }
            if(offset >= 8 && offset <= 0x10)
            {
                int pll = (int)(offset / 4) - 2;
                if(pll == 2 && (value >> 26) == 3)
                {
                    this.Log(LogLevel.Error, "SYSCTL reserved PLL2 reference");
                    return;
                }
                bool relock = ((previous ^ value) & 0x0c3fffff) != 0;
                if(pll == 0 && (registers[0x20 / 4] & 1) != 0 && (value & PllBypass) == 0
                    && (relock || (value & PllOutput) == 0 || !Locked(0)))
                {
                    this.Log(LogLevel.Error, "SYSCTL changed PLL0 while ACLK uses its unlocked output");
                    return;
                }
                if(relock)
                {
                    lockAt[pll] = Now + 10;
                }
            }
            registers[offset / 4] = value;
            if(offset == 8 || offset == 0x20)
            {
                UpdateTimer();
            }
            if(offset == 0x2c || offset == 0x50)
            {
                WatchdogClockChanged?.Invoke();
            }
        }

        private void UpdateTimer()
        {
            if(Aclk != 0)
            {
                clint.Frequency = Aclk / 50;
            }
        }

        private ulong Aclk => (registers[0x20 / 4] & 1) == 0
            ? Crystal : PllRate(0) / (2u << (int)((registers[0x20 / 4] >> 1) & 3));

        private ulong PllRate(int pll)
        {
            uint value = registers[2 + pll];
            ulong parent = PllParent(pll, value);
            if((value & PllBypass) != 0)
            {
                return parent;
            }
            return (value & PllOutput) != 0 && Locked(pll)
                ? Vco(parent, value) / (1 + ((value >> 10) & 15)) : 0;
        }

        private bool Locked(int pll)
        {
            uint value = registers[2 + pll];
            if((value & 0x00300000) != 0x00200000 || Now < lockAt[pll])
            {
                return false;
            }
            ulong parent = PllParent(pll, value);
            ulong reference = parent / (1 + (value & 15));
            ulong vco = Vco(parent, value);
            return reference >= 13_671_900 && vco >= 350_000_000 && vco <= 1_750_000_000;
        }

        private static ulong Vco(ulong parent, uint value) =>
            parent * (1 + ((value >> 4) & 63)) / (1 + (value & 15));

        private ulong PllParent(int pll, uint value) =>
            pll == 2 && (value >> 26) != 0 ? PllRate((int)(value >> 26) - 1) : Crystal;

        private double Now => machine.ElapsedVirtualTime.TimeElapsed.TotalMilliseconds * 1000;

        private static bool IsRegister(long offset) =>
            offset >= 0 && offset < 0x70 && (offset & 3) == 0 && offset != 0x14 && offset != 0x1c;

        // Canaan SDK sysctl.h register fields, in register order.
        private static readonly uint[] Writable = {
            0, 0, 0x07ff_ffff, 0x03ff_ffff, 0x0fff_ffff, 0, 0, 0,
            0xffff, 1, 0x3f, 0x2fff_ffff, 0, 0x27ff_ffff, 0x000f_ffff, uint.MaxValue,
            0x00ff_ffff, uint.MaxValue, uint.MaxValue, uint.MaxValue, 0xffff, 0x43f, 0x01ff_ffff, 0xf,
            0, 0x3fff_ffff, 0x3f, 0xff,
        };

        private const uint PllBypass = 1 << 23;
        private const uint PllOutput = 1 << 25;
        private const uint Crystal = 26_000_000;
        private readonly IMachine machine;
        private readonly CoreLevelInterruptor clint;
        private uint pendingReset = 2;
        private readonly uint[] registers = new uint[0x70 / 4];
        private readonly double[] lockAt = new double[3];
    }
}
