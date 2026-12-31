using System;
using System.Collections.Generic;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.DMA;
using Antmicro.Renode.Peripherals.Miscellaneous;

namespace Antmicro.Renode.Peripherals.SPI
{
    public interface ICubeSpiTarget : IPeripheral
    {
        uint Exchange(int select, int bits, int format, uint word, ulong clock);
    }

    // SPI0 and SPI1 use the same DW_apb_ssi register layout.
    public sealed class CubeSpi : IDoubleWordPeripheral, IKnownSize, ICubeDmaPort
    {
        public CubeSpi(CubeSysctl sysctl, int index, ICubeSpiTarget target)
        {
            this.sysctl = sysctl;
            this.index = index;
            Target = target;
        }

        public ICubeSpiTarget Target { get; }
        public long Size => 0x11c;
        public bool CanRead => (regs[0x4c / 4] & 1) != 0 && Received != 0;
        public bool CanWrite => (regs[0x4c / 4] & 2) != 0 && regs[2] == 1 && tx.Count < 32;

        public void Stall()
        {
            stalled = true;
        }

        public void Reset()
        {
            Array.Clear(regs, 0, regs.Length);
            tx.Clear();
            rx.Clear();
            remaining = 0;
            stalled = false;
        }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 0x20: return (uint)tx.Count;
                case 0x24: return (uint)Received;
                case 0x28 when stalled: return 1;
                case 0x28: return (tx.Count == 0 ? 4u : 0u) | (tx.Count < 32 ? 2u : 0u)
                    | (Received != 0 ? 8u : 0u) | (Received == 32 ? 16u : 0u);
                case 0x30: case 0x34: return (Received > regs[0x1c / 4] ? 16u : 0u) | (tx.Count == 0 ? 1u : 0u);
                case 0x48: return 0;
            }
            if(IsFifo(offset))
            {
                if(rx.Count != 0)
                {
                    return rx.Dequeue();
                }
                if(remaining != 0)
                {
                    remaining--;
                    return Exchange(uint.MaxValue);
                }
            }
            else if(IsRegister(offset))
            {
                return regs[offset / 4];
            }
            this.Log(LogLevel.Error, "SPI read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(IsFifo(offset) && regs[2] != 0 && tx.Count < 32)
            {
                tx.Enqueue(value);
                Shift();
                return;
            }
            if(IsRegister(offset))
            {
                regs[offset / 4] = value;
                if(offset == 0x08 && value == 0)
                {
                    tx.Clear();
                    rx.Clear();
                    remaining = 0;
                }
                if(offset == 0x10)
                {
                    Shift();
                }
                return;
            }
            this.Log(LogLevel.Error, "SPI write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
        }

        private int Received => Math.Min(rx.Count + remaining, 32);

        private void Shift()
        {
            if(regs[0x08 / 4] == 0 || regs[0x10 / 4] == 0 || tx.Count == 0)
            {
                return;
            }
            uint mode = (regs[0] >> 8) & 3;
            while(tx.Count != 0)
            {
                uint value = tx.Dequeue();
                if(mode != 2)
                {
                    uint reply = Exchange(value);
                    if(mode == 0)
                    {
                        if(rx.Count == 32)
                        {
                            this.Log(LogLevel.Error, "SPI receive FIFO overflow");
                            return;
                        }
                        rx.Enqueue(reply);
                    }
                }
            }
            if(mode >= 2)
            {
                remaining = (int)(regs[1] & 0xffff) + 1;
            }
        }

        private uint Exchange(uint word)
        {
            int bits = (int)((regs[0] >> 16) & 31) + 1;
            uint select = regs[0x10 / 4];
            if(bits < 4 || (select & (select - 1)) != 0 || select > 8)
            {
                this.Log(LogLevel.Error, "SPI invalid frame size {0} or chip select 0x{1:x}", bits, select);
                return 0;
            }
            ulong clock = sysctl.SpiRate(index, regs[0x14 / 4]);
            return clock == 0 ? 0 : Target.Exchange((int)select, bits, (int)((regs[0] >> 21) & 3), word, clock);
        }

        private static bool IsFifo(long offset) => offset >= 0x60 && offset <= 0xec && offset % 4 == 0;

        private static bool IsRegister(long offset)
        {
            switch(offset)
            {
                case 0x00: case 0x04: case 0x08: case 0x10: case 0x14: case 0x18:
                case 0x1c: case 0x2c: case 0x4c: case 0x50: case 0x54:
                case 0xf0: case 0xf4: case 0x118:
                    return true;
                default:
                    return false;
            }
        }

        private readonly CubeSysctl sysctl;
        private readonly int index;
        private readonly uint[] regs = new uint[0x11c / 4];
        private readonly Queue<uint> tx = new Queue<uint>();
        private readonly Queue<uint> rx = new Queue<uint>();
        private int remaining;
        private bool stalled;
    }
}
