using System;

using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.I2C;

namespace Antmicro.Renode.Peripherals.Input
{
    // FT6206 and FT6336G use the same contact report. Glass coordinates are landscape.
    public class DiscoTouch : II2CPeripheral
    {
        public DiscoTouch(byte id)
        {
            this.id = id;
        }

        public void Move(int x, int y)
        {
            if(x < 0 || x >= 800 || y < 0 || y >= 480)
            {
                throw new ArgumentOutOfRangeException("Touch outside the glass");
            }
            rawX = 479 - y;
            rawY = x;
            if(down)
            {
                eventType = 2;
            }
        }

        public void MovePortrait(int x, int y)
        {
            if(x < 0 || x >= 480 || y < 0 || y >= 800)
            {
                throw new ArgumentOutOfRangeException("Touch outside portrait glass");
            }
            Move(y, 479 - x);
        }

        public void Press()
        {
            down = true;
            eventType = 0;
        }

        public void Release()
        {
            down = false;
        }

        // What the contact count says while no finger is down. The part answers 255 when it wakes up.
        public byte Idle { get; set; }
        public bool Second { get; set; }

        public void Write(byte[] data)
        {
            if(data.Length == 0)
            {
                return;
            }
            address = data[0];
            if(data.Length > 1 && address != 0xA4 && address != 0)
            {
                this.Log(LogLevel.Error, "Unsupported touch write to 0x{0:X}", address);
            }
        }

        public byte[] Read(int count)
        {
            var answer = new byte[count];
            for(var i = 0; i < count; i++)
            {
                switch(address++)
                {
                    case 0: case 1: break;
                    case 2: answer[i] = down ? (byte)(Second ? 2 : 1) : Idle; break;
                    case 3: answer[i] = (byte)((rawX >> 8) | (eventType << 6)); break;
                    case 4: answer[i] = (byte)rawX; break;
                    case 5: answer[i] = (byte)(rawY >> 8); break;
                    case 6: answer[i] = (byte)rawY; break;
                    case 7: answer[i] = 64; break;
                    case 8: answer[i] = 0x10; break;
                    case 0xA8: answer[i] = id; break;
                    default:
                        this.Log(LogLevel.Error, "Unsupported touch read at 0x{0:X}", address - 1);
                        break;
                }
            }
            return answer;
        }

        public void FinishTransmission()
        {
        }

        public void Reset()
        {
            down = false;
            address = 0;
        }

        private readonly byte id;
        private int address, rawX, rawY, eventType;
        private bool down;
    }
}

namespace Antmicro.Renode.Peripherals.I2C
{
    using Antmicro.Renode.Core;
    using Antmicro.Renode.Peripherals.Bus;

    // RM0386 SR1.AF is cleared by writing zero, not by reading SR1.
    public class DiscoI2c : STM32F1_I2C, IDoubleWordPeripheral, IWordPeripheral
    {
        public DiscoI2c(IMachine machine) : base(machine)
        {
        }

        public new uint ReadDoubleWord(long offset)
        {
            var result = base.ReadDoubleWord(offset);
            if(offset == 0x14)
            {
                acknowledgeFailure |= result & (1 << 10);
                result |= acknowledgeFailure;
            }
            return result;
        }

        public new void WriteDoubleWord(long offset, uint value)
        {
            if((offset == 0x14 && (value & (1 << 10)) == 0) ||
               (offset == 0 && (value & 1) == 0))
            {
                acknowledgeFailure = 0;
            }
            base.WriteDoubleWord(offset, value);
        }

        public new ushort ReadWord(long offset)
        {
            return (ushort)ReadDoubleWord(offset);
        }

        public new void WriteWord(long offset, ushort value)
        {
            WriteDoubleWord(offset, value);
        }

        public override void Reset()
        {
            base.Reset();
            acknowledgeFailure = 0;
        }

        private uint acknowledgeFailure;
    }
}
