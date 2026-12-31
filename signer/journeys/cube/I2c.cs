using System;
using System.Collections.Generic;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Miscellaneous;
using Antmicro.Renode.Peripherals.Video;

namespace Antmicro.Renode.Peripherals.I2C
{
    public sealed class CubeI2c : IDoubleWordPeripheral, IKnownSize
    {
        public CubeI2c(CubePins pins, CubeSysctl sysctl, CubeCamera sensor = null)
        {
            this.pins = pins;
            this.sysctl = sysctl;
            this.sensor = sensor;
            Reset();
        }

        public long Size => 0xa4;

        public void Stall()
        {
            stalled = true;
        }

        public void Reset()
        {
            Array.Clear(controller, 0, controller.Length);
            Array.Clear(device, 0, device.Length);
            if(sensor != null)
            {
                device[0x0a] = 0x77;
                device[0x0b] = 0x42;
                device[0x1c] = 0x7f;
                device[0x1d] = 0xa2;
            }
            else
            {
                device[0] = 0x30; // USB present and valid.
                device[1] = 0x20; // Battery present.
                device[0x78] = 0xd7; // 3440 ADC counts at 1.1 mV/count.
            }
            stalled = false;
            ResetTransaction();
        }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 0x10:
                    return incoming.Count == 0 ? 0u : incoming.Dequeue();
                case 0x20: return abort == 0 ? 0u : (1u << 6) & controller[0x30 / 4];
                case 0x34: return (abort == 0 ? 0u : 1u << 6) | (1u << 4);
                case 0x40: case 0x54:
                    abort = 0;
                    return 0;
                case 0x70:
                    // This controller ends a transmit burst when the FIFO empties.
                    writing = false;
                    return 6u | (incoming.Count != 0 ? 8u : 0u);
                case 0x74: return 0;
                case 0x78: return (uint)incoming.Count;
                case 0x80: return abort;
                case 0x9c: return controller[0x6c / 4];
            }
            if(IsStorage(offset))
            {
                return controller[offset / 4];
            }
            this.Log(LogLevel.Error, "I2C read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0x10 && controller[0x6c / 4] == 1)
            {
                if(value > 0x7ff)
                {
                    this.Log(LogLevel.Error, "I2C invalid data command 0x{0:x}", value);
                    return;
                }
                // The schematic's I2C1 nets are attached to controller 0 by MaixPy.
                bool connected = sensor != null
                    ? sensor.Powered && controller[1] == 0x21 && pins.Function(41) == 130 && pins.Function(40) == 131
                    : controller[1] == 0x34 && pins.Function(30) == 126 && pins.Function(31) == 127;
                if(stalled)
                {
                    return;
                }
                if(!connected)
                {
                    abort = 1; // No ACK on the address.
                    return;
                }
                if((value & 0x100) != 0)
                {
                    writing = false;
                    incoming.Enqueue(device[register++]);
                }
                else if(!writing || (value & 0x400) != 0)
                {
                    register = (byte)value;
                    writing = true;
                }
                else if(sensor != null)
                {
                    if(register != 0x0a && register != 0x0b && register != 0x1c && register != 0x1d)
                    {
                        device[register] = (byte)value;
                    }
                    register++;
                }
                else if(register >= 0x44 && register <= 0x47)
                {
                    device[register++] &= (byte)~value;
                }
                else if(register == 0x32 && (value & 0x80) != 0)
                {
                    // EXTEN, one of the outputs that this ends, is the switch of the module's 5 V.
                    sysctl.SwitchOff();
                }
                else if(register >= 0x10 && register <= 0x43 || register >= 0x80 && register <= 0x84)
                {
                    device[register++] = (byte)value;
                }
                else
                {
                    this.Log(LogLevel.Error, "AXP173 unsupported register write 0x{0:x2}", register);
                }
                if((value & 0x200) != 0)
                {
                    writing = false;
                }
                return;
            }
            if(IsStorage(offset))
            {
                controller[offset / 4] = value;
                if(offset == 0x6c && value == 0)
                {
                    ResetTransaction();
                }
                return;
            }
            this.Log(LogLevel.Error, "I2C write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
        }

        private void ResetTransaction()
        {
            abort = 0;
            writing = false;
            incoming.Clear();
        }

        private static bool IsStorage(long offset)
        {
            switch(offset)
            {
                case 0x00: case 0x04: case 0x08: case 0x14: case 0x18: case 0x1c: case 0x24: case 0x28:
                case 0x30: case 0x38: case 0x3c: case 0x6c: case 0x7c: case 0x88: case 0x8c:
                case 0x90: case 0xa0:
                    return true;
                default:
                    return false;
            }
        }

        private readonly CubePins pins;
        private readonly CubeSysctl sysctl;
        private readonly CubeCamera sensor;
        private readonly uint[] controller = new uint[0xa4 / 4];
        private readonly byte[] device = new byte[256];
        private readonly Queue<byte> incoming = new Queue<byte>();
        private byte register;
        private uint abort;
        private bool writing;
        private bool stalled;
    }
}
