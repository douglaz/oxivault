using System;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Miscellaneous;
using Antmicro.Renode.Peripherals.SD;

namespace Antmicro.Renode.Peripherals.SPI
{
    public sealed class CubeCard : ICubeSpiTarget
    {
        public CubeCard(CubePins pins, CubeGpioHs gpio, CubeSysctl sysctl)
        {
            this.pins = pins;
            this.gpio = gpio;
            this.sysctl = sysctl;
        }

        public void Insert(string path, long capacity)
        {
            Pull();
            card = new SDCard(path, capacity, persistent: true, spiMode: true);
        }

        public void Pull()
        {
            card?.Dispose();
            card = null;
            selected = false;
        }

        public void InterruptWrite(int dataBytes, bool power)
        {
            if(dataBytes <= 0 || dataBytes > 512)
            {
                throw new ArgumentOutOfRangeException(nameof(dataBytes));
            }
            interruptAt = dataBytes;
            cutPower = power;
        }

        public void Reset()
        {
            card?.Reset();
            selected = false;
        }

        public uint Exchange(int select, int bits, int format, uint word, ulong clock)
        {
            if(card == null)
            {
                return uint.MaxValue >> (32 - bits);
            }
            if(format != 0 || bits % 8 != 0 || pins.Function(26) != 71
                || pins.Function(27) != 83 || pins.Function(28) != 70)
            {
                this.Log(LogLevel.Error, "SD card transfer with invalid pin or frame configuration");
                return uint.MaxValue >> (32 - bits);
            }
            if(!gpio.Drives(29, false))
            {
                if(selected)
                {
                    card.FinishTransmission();
                }
                selected = false;
                inWrite = false;
                writeData = 0;
                return uint.MaxValue >> (32 - bits);
            }
            uint result = 0;
            for(int shift = bits - 8; shift >= 0; shift -= 8)
            {
                byte data = (byte)(word >> shift);
                if(!selected)
                {
                    if(data == 0x40 && clock > 400_000)
                    {
                        this.Log(LogLevel.Error, "SD initialization clock exceeds 400 kHz: {0}", clock);
                        return uint.MaxValue >> (32 - bits);
                    }
                    inWrite = data == 0x58; // CMD24, single block write.
                    selected = true;
                    writeData = 0;
                    headerBytes = 6;
                }
                result = (result << 8) | (card?.Transmit(data) ?? 0xffu);
                if(headerBytes != 0)
                {
                    headerBytes--;
                }
                else if(inWrite && interruptAt != 0)
                {
                    if(writeData != 0 || data == 0xfe)
                    {
                        if(writeData++ == interruptAt)
                        {
                            this.Log(LogLevel.Info, "SD interrupted after {0} data bytes", interruptAt);
                            interruptAt = 0;
                            Pull();
                            if(cutPower)
                            {
                                sysctl.Restart(2);
                            }
                        }
                    }
                }
            }
            return result;
        }

        private readonly CubePins pins;
        private readonly CubeGpioHs gpio;
        private readonly CubeSysctl sysctl;
        private int interruptAt, writeData, headerBytes;
        private bool cutPower, inWrite;
        private SDCard card;
        private bool selected;
    }
}
