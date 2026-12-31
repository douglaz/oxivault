using System;
using System.Collections.Generic;
using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;

namespace Antmicro.Renode.Peripherals.GPIOPort
{
    public sealed class CubeGpioHs : IDoubleWordPeripheral, IKnownSize, INumberedGPIOOutput
    {
        public CubeGpioHs(CubePins pins)
        {
            this.pins = pins;
            var lines = new Dictionary<int, IGPIO>();
            for(int n = 0; n < 32; n++)
            {
                lines.Add(n, new GPIO());
            }
            Connections = lines;
        }

        public event Action Written;

        public long Size => 0x44;
        public IReadOnlyDictionary<int, IGPIO> Connections { get; }

        public void Reset()
        {
            Array.Clear(regs, 0, regs.Length);
            pressed = 0;
            UpdateInterrupts();
        }

        public void Button(int pad, bool down)
        {
            if(pad != 10 && pad != 11 && pad != 16)
            {
                throw new ArgumentException("Cube button pads are 10, 11 and 16", nameof(pad));
            }
            uint before = Input();
            pressed = down ? pressed | (1u << pad) : pressed & ~(1u << pad);
            uint after = Input();
            regs[0x1c / 4] |= ~before & after;
            regs[0x24 / 4] |= before & ~after;
            UpdateInterrupts();
        }

        public bool Drives(int pad, bool high)
        {
            int line = pins.Function(pad) - 24;
            if(line < 0 || line >= 32 || !pins.OutputEnabled(pad))
            {
                return false;
            }
            uint bit = 1u << line;
            return (regs[2] & bit) != 0 && (((regs[3] ^ regs[0x40 / 4]) & bit) != 0) == high;
        }

        public uint ReadDoubleWord(long offset)
        {
            if(offset >= 0 && offset < Size && offset % 4 == 0)
            {
                switch(offset)
                {
                    case 0x00: return Input();
                    case 0x2c: return Input();
                    case 0x34: return ~Input() & regs[1];
                    default: return regs[offset / 4];
                }
            }
            this.Log(LogLevel.Error, "GPIOHS read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset > 0 && offset < Size && offset % 4 == 0)
            {
                if(offset == 0x1c || offset == 0x24)
                {
                    regs[offset / 4] &= ~value;
                }
                else if(offset != 0x2c && offset != 0x34)
                {
                    regs[offset / 4] = value;
                }
                UpdateInterrupts();
                Written?.Invoke();
                return;
            }
            this.Log(LogLevel.Error, "GPIOHS write at unsupported offset 0x{0:x}", offset);
        }

        private uint Input()
        {
            const uint buttons = (1u << 10) | (1u << 11) | (1u << 16);
            uint input = 0;
            for(int pad = 0; pad < 48; pad++)
            {
                int line = pins.Function(pad) - 24;
                if(line >= 0 && line < 32 && pins.InputEnabled(pad)
                    && ((regs[4] & (1u << line)) != 0 || pins.PulledUp(pad)
                        || (pad < 32 && (buttons & (1u << pad)) != 0))
                    && (pad >= 32 || (pressed & (1u << pad)) == 0))
                {
                    input |= 1u << line;
                }
            }
            return input & regs[1];
        }

        private void UpdateInterrupts()
        {
            uint input = Input();
            uint active = (regs[6] & regs[7]) | (regs[8] & regs[9])
                | (regs[10] & input) | (regs[12] & ~input & regs[1]);
            for(int n = 0; n < 32; n++)
            {
                Connections[n].Set((active & (1u << n)) != 0);
            }
        }

        private readonly CubePins pins;
        private readonly uint[] regs = new uint[17];
        private uint pressed;
    }
}
