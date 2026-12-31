using System;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;

namespace Antmicro.Renode.Peripherals.GPIOPort
{
    public sealed class CubePins : IDoubleWordPeripheral, IKnownSize
    {
        public CubePins()
        {
            Reset();
        }

        public long Size => 0x100;

        public int Function(int pin) => (int)(words[pin] & 0xff);

        public bool OutputEnabled(int pin) => (words[pin] & (1u << 12)) != 0;
        public bool InputEnabled(int pin) => (words[pin] & (1u << 20)) != 0;
        public bool PulledUp(int pin) => (words[pin] & (1u << 16)) != 0;

        public void Reset()
        {
            Array.Clear(words, 0, words.Length);
            for(int pin = 0; pin < 48; pin++)
            {
                words[pin] = pin < 4 ? (uint)pin : 0xff;
            }
            words[48] = words[56] = 1u << 16; // Arbitration input of SPI0.
            words[50] = words[58] = 1u << 18;  // Arbitration input of SPI1.
        }

        public uint ReadDoubleWord(long offset)
        {
            if(offset >= 0 && offset < Size && (offset & 3) == 0)
            {
                return words[offset / 4];
            }
            this.Log(LogLevel.Error, "FPIOA read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset >= 0 && offset < Size && (offset & 3) == 0
                && (offset >= 0xc0 || (value & 0x7f040000) == 0))
            {
                words[offset / 4] = offset < 0xc0 ? value & 0x00ffffff : value;
                return;
            }
            this.Log(LogLevel.Error, "FPIOA write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
        }

        private readonly uint[] words = new uint[64];
    }
}
