using System;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;

namespace Antmicro.Renode.Peripherals.GPIOPort
{
    public sealed class CubeGpio : IDoubleWordPeripheral, IKnownSize
    {
        public long Size => 0x74;

        public void Reset()
        {
            output = direction = 0;
        }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 0x00: return output;
                case 0x04: return direction;
                case 0x50: return output & direction;
                default:
                    this.Log(LogLevel.Error, "GPIO read at unsupported offset 0x{0:x}", offset);
                    return 0;
            }
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(value <= 0xff)
            {
                switch(offset)
                {
                    case 0x00: output = value; return;
                    case 0x04: direction = value; return;
                }
            }
            this.Log(LogLevel.Error, "GPIO write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
        }

        private uint output;
        private uint direction;
    }
}
