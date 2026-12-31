using System;
using System.IO;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Miscellaneous;
using Antmicro.Renode.Peripherals.SD;
using Antmicro.Renode.Utilities;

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
            Remove();
            this.path = path;
            this.capacity = capacity;
            card = new SDCard(path, capacity, persistent: true, spiMode: true);
            blockAddressed = SDHelpers.TypeFromCapacity((ulong)capacity) != CardType.StandardCapacity_SC;
            writeNumber = 0;
        }

        public void InterruptWrite(int block, int wireByte, int tornPrefix, bool power)
        {
            if(block <= 0 || wireByte <= 0 || wireByte > WriteResponse + 3
                || tornPrefix < 0 || tornPrefix >= SectorSize || (tornPrefix != 0 && wireByte != WriteResponse + 1))
            {
                throw new ArgumentException("Invalid SD write interruption");
            }
            writeNumber = 0;
            interruptBlock = block;
            interruptByte = wireByte;
            this.tornPrefix = tornPrefix;
            cutPower = power;
        }

        public void Stall()
        {
            stalled = true;
        }

        public bool CheckWriteCrc { get; set; }

        public void CorruptNextRead()
        {
            corruptNextRead = true;
        }

        public void Reset()
        {
            stalled = false;
            card?.Reset();
            selected = false;
            writePosition = 0;
        }

        public uint Exchange(int select, int bits, int format, uint word, ulong clock)
        {
            uint floating = uint.MaxValue >> (32 - bits);
            if(card == null)
            {
                return floating;
            }
            if(format != 0 || bits % 8 != 0 || pins.Function(26) != 71
                || pins.Function(27) != 83 || pins.Function(28) != 70)
            {
                this.Log(LogLevel.Error, "SD card transfer with invalid pin or frame configuration");
                return floating;
            }
            if(!gpio.Drives(29, false))
            {
                if(selected)
                {
                    card.FinishTransmission();
                }
                selected = false;
                writePosition = 0;
                return floating;
            }

            uint result = 0;
            for(int shift = bits - 8; shift >= 0; shift -= 8)
            {
                byte data = (byte)(word >> shift);
                if(!selected && card != null)
                {
                    selected = true;
                    corruptRead = corruptNextRead && data == 0x51; // CMD17
                    seenToken = false;
                    if(data == 0x40 && clock > 400_000)
                    {
                        this.Log(LogLevel.Error, "SD initialization clock exceeds 400 kHz: {0}", clock);
                        return floating;
                    }
                    if(data == 0x58) // CMD24, single block write.
                    {
                        writeNumber++;
                        writePosition = 1;
                        address = 0;
                    }
                }
                byte reply = card == null ? (byte)0xff : writePosition == 0 ? card.Transmit(data) : WriteByte(data);
                if(corruptRead && seenToken)
                {
                    reply ^= 1; // Change the first data byte, preserving the checksum supplied by SDCard.
                    corruptRead = corruptNextRead = false;
                }
                else if(corruptRead && reply == 0xfe)
                {
                    seenToken = true;
                }
                result = (result << 8) | reply;
            }
            return result;
        }

        private byte WriteByte(byte data)
        {
            if(stalled && writePosition == WriteResponse + 1)
            {
                return 0;
            }
            int position = writePosition++;
            if(position >= 2 && position <= 5)
            {
                address = (address << 8) | data;
            }
            if(position == 6)
            {
                this.Log(LogLevel.Info, "SD write {0}, sector {1}", writeNumber, Sector);
            }
            if(position > WriteToken && position <= WriteToken + SectorSize)
            {
                payload[position - WriteToken - 1] = data;
            }
            if(position > WriteToken + SectorSize && position < WriteResponse)
            {
                wireCrc = (ushort)((wireCrc << 8) | data);
            }
            if(position == WriteResponse && CheckWriteCrc && wireCrc != crc16.Calculate(payload))
            {
                this.Log(LogLevel.Error, "Wrong SD write checksum");
            }

            byte result;
            switch(position)
            {
                // Renode SDCard persists on its data response. Hand that byte
                // to it during programming so the host can observe busy first.
                case WriteResponse: result = 5; break;
                case WriteResponse + 1: result = 0; break;
                case WriteResponse + 2:
                    if(card.Transmit(data) != 5)
                    {
                        this.Log(LogLevel.Error, "SD write did not reach its data response");
                    }
                    result = 0;
                    break;
                default: result = card.Transmit(data); break;
            }

            if(writeNumber == interruptBlock && position == interruptByte)
            {
                Interrupt();
            }
            return result;
        }

        private void Interrupt()
        {
            this.Log(LogLevel.Info, "SD {0} at write {1}, byte {2}, sector {3}, prefix {4}",
                cutPower ? "power cut" : "removal", writeNumber, interruptByte, Sector, tornPrefix);
            interruptBlock = 0;
            Remove();
            if(tornPrefix != 0)
            {
                using(var image = File.OpenWrite(path))
                {
                    image.Position = (long)Sector * SectorSize;
                    image.Write(payload, 0, tornPrefix);
                }
            }
            if(cutPower)
            {
                Insert(path, capacity);
                sysctl.Restart(2);
            }
        }

        public void Remove()
        {
            card?.Dispose();
            card = null;
            selected = false;
            corruptNextRead = corruptRead = false;
            writePosition = 0;
        }

        private uint Sector => blockAddressed ? address : address / SectorSize;

        private const int SectorSize = 512;
        private const int WriteToken = 9; // Six command bytes, one idle byte and R1.
        private const int WriteResponse = WriteToken + SectorSize + 3; // Data, two CRC bytes, response.
        private readonly CubePins pins;
        private readonly CubeGpioHs gpio;
        private readonly CubeSysctl sysctl;
        private readonly byte[] payload = new byte[SectorSize];
        private readonly CRCEngine crc16 = new CRCEngine(0x1021, 16, false, false, 0);
        private string path;
        private long capacity;
        private uint address;
        private ushort wireCrc;
        private int writeNumber, writePosition, interruptBlock, interruptByte, tornPrefix;
        private bool blockAddressed, cutPower, selected, stalled;
        private bool corruptNextRead, corruptRead, seenToken;
        private SDCard card;
    }
}
