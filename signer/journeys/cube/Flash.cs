using System;
using System.IO;
using System.Collections.Generic;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.DMA;
using Antmicro.Renode.Peripherals.Miscellaneous;

namespace Antmicro.Renode.Peripherals.SPI
{
    public sealed class CubeFlash : IBytePeripheral, IWordPeripheral, IDoubleWordPeripheral, IKnownSize, ICubeDmaPort
    {
        public CubeFlash(CubeSysctl sysctl)
        {
            this.sysctl = sysctl;
            Array.Fill(flash, (byte)0xff);
        }

        public long Size => flash.Length;

        public bool CanRead => (registers[0x4c / 4] & 1) != 0 && remaining != 0;
        public bool CanWrite => (registers[0x4c / 4] & 2) != 0
            && registers[0x08 / 4] == 1 && (registers[0x10 / 4] == 1 || tx.Count < 32);

        public void AllowProgramForJudge()
        {
            judge = true;
        }

        public void LoadFlash(string path)
        {
            var image = File.ReadAllBytes(path);
            if(image.Length != flash.Length)
            {
                throw new ArgumentException("Expected a 16 MiB flash image", nameof(path));
            }
            image.CopyTo(flash, 0);
        }

        public void Reset()
        {
            Array.Clear(registers, 0, registers.Length);
            tx.Clear();
            remaining = 0;
            status1 = 0;
            status2 = 0;
        }

        public byte ReadByte(long offset) => (byte)ReadFlash(offset, 1);
        public ushort ReadWord(long offset) => (ushort)ReadFlash(offset, 2);
        public uint ReadDoubleWord(long offset)
        {
            if(sysctl.FlashXip)
            {
                return ReadFlash(offset, 4);
            }
            switch(offset)
            {
                case 0x20: return (uint)tx.Count;
                case 0x24: return (uint)Math.Min(remaining, 32);
                case 0x28: return remaining != 0 ? 0x0eu : 6u;
                case 0x34: return remaining != 0 ? 0x14u : 4u;
            }
            if(IsFifo(offset))
            {
                return ReadFrame();
            }
            if(IsRegister(offset))
            {
                return registers[offset / 4];
            }
            this.Log(LogLevel.Error, "SPI3 register read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteByte(long offset, byte value) => RejectWrite(offset);
        public void WriteWord(long offset, ushort value) => RejectWrite(offset);
        public void WriteDoubleWord(long offset, uint value)
        {
            if(!judge)
            {
                RejectWrite(offset);
                return;
            }
            if(IsFifo(offset) && registers[0x08 / 4] == 1 && !sysctl.FlashXip)
            {
                tx.Add(value);
                if(registers[0x10 / 4] == 1)
                {
                    StartRead();
                }
                return;
            }
            // The controller's registers remain writable while XIP reads are selected.
            if(IsRegister(offset))
            {
                if((offset == 0x08 || offset == 0x10) && value == 0)
                {
                    FinishTransfer();
                }
                registers[offset / 4] = value;
                if(offset == 0x10 && value == 1 && !sysctl.FlashXip)
                {
                    StartRead();
                }
                return;
            }
            RejectWrite(offset);
        }

        private int BytesPerFrame => ((int)(registers[0] & 0x1f) + 1) / 8;

        private void StartRead()
        {
            uint mode = (registers[0] >> 10) & 3;
            if(mode != 2 && mode != 3 || registers[0x08 / 4] != 1 || tx.Count == 0 || remaining != 0)
            {
                return;
            }
            byte command = (byte)tx[0];
            int addressWords = (registers[0] >> 22) == 0 ? 4 : 2;
            switch(command)
            {
                case 0x03: case 0x0b: case 0x3b: case 0x6b: case 0xbb: case 0xeb:
                    if(tx.Count < addressWords)
                    {
                        return;
                    }
                    cursor = addressWords == 4
                        ? ((tx[1] & 0xff) << 16) | ((tx[2] & 0xff) << 8) | (tx[3] & 0xff)
                        : (command == 0xbb || command == 0xeb ? tx[1] >> 8 : tx[1]);
                    break;
                default:
                    cursor = 0;
                    break;
            }
            if(sysctl.SpiRate(3, registers[0x14 / 4]) == 0)
            {
                return;
            }
            opcode = command;
            remaining = (int)(registers[1] & 0xffff) + 1;
            tx.Clear();
        }

        private uint ReadFrame()
        {
            if(remaining == 0 || BytesPerFrame == 0)
            {
                this.Log(LogLevel.Error, "SPI3 receive FIFO empty or has invalid frame width");
                return 0;
            }
            remaining--;
            uint result = 0;
            for(int n = 0; n < BytesPerFrame; n++)
            {
                result = (result << 8) | ReadSerialByte();
            }
            return result;
        }

        private uint ReadSerialByte()
        {
            switch(opcode)
            {
                // GD25LQ128 manufacturer and device IDs.
                case 0x90: return (cursor++ & 1) == 0 ? 0xc8u : 0x17u;
                case 0x9f:
                    var id = new byte[] { 0xc8, 0x60, 0x18 };
                    return id[cursor++ % id.Length];
                case 0x05: return status1;
                case 0x35: return status2;
                case 0x03: case 0x0b: case 0x3b: case 0x6b: case 0xbb: case 0xeb:
                    return flash[cursor++ & ((uint)flash.Length - 1)];
                default:
                    this.Log(LogLevel.Error, "SPI3 unsupported flash read command 0x{0:x2}", opcode);
                    return 0xff;
            }
        }

        private void FinishTransfer()
        {
            if(tx.Count != 0 && registers[0x10 / 4] == 1 && !sysctl.FlashXip)
            {
                FinishCommand();
            }
            tx.Clear();
            remaining = 0;
        }

        private void FinishCommand()
        {
            byte command = (byte)tx[0];
            if(command == 0x06)
            {
                status1 |= 2;
                return;
            }
            if(command == 0x04)
            {
                status1 &= 0xfd;
                return;
            }
            if((status1 & 2) == 0)
            {
                this.Log(LogLevel.Error, "Flash command 0x{0:x2} without write-enable latch", command);
                return;
            }
            status1 &= 0xfd;
            if(command == 0x01 && tx.Count >= 2)
            {
                status1 = (byte)(tx[1] & 0xfc);
                if(tx.Count >= 3)
                {
                    status2 = (byte)tx[2];
                }
                return;
            }
            if(command == 0x31 && tx.Count == 2)
            {
                status2 = (byte)tx[1];
                return;
            }
            int header = command == 0x32 ? 2 : 4;
            if(tx.Count >= header && (command == 0x20 || command == 0x02 || command == 0x32))
            {
                int address = header == 2 ? (int)(tx[1] & 0xffffff)
                    : (int)(((tx[1] & 0xff) << 16) | ((tx[2] & 0xff) << 8) | (tx[3] & 0xff));
                if(command == 0x20)
                {
                    Array.Fill(flash, (byte)0xff, address & ~4095, 4096);
                }
                else
                {
                    for(int n = header; n < tx.Count; n++)
                    {
                        flash[(address & ~255) | ((address + n - header) & 255)] &= (byte)tx[n];
                    }
                }
                return;
            }
            this.Log(LogLevel.Error, "Unsupported flash command 0x{0:x2} ({1} frames)", command, tx.Count);
        }

        private static bool IsFifo(long offset) => offset >= 0x60 && offset <= 0xec && (offset & 3) == 0;

        private uint ReadFlash(long offset, int width)
        {
            // 0xEB fast quad I/O, 24-bit address, 8-bit instruction, chip select 0.
            const uint format = (3u << 0) | (3u << 2) | (15u << 4) | (3u << 9) | (1u << 22);
            const uint quadRead = (2u << 0) | (1u << 2) | (6u << 4) | (2u << 9) | (1u << 22);
            uint control = registers[0x108 / 4];
            if(!sysctl.FlashXip || registers[0x08 / 4] != 1 || registers[0x10c / 4] != 1
                || registers[0x100 / 4] != 0xeb || (control & format) != quadRead
                || offset < 0 || offset + width > flash.Length)
            {
                this.Log(LogLevel.Error, "SPI3 read 0x{0:x} without supported flash transfer (XIP_CTRL 0x{1:x})",
                    offset, control);
                return 0;
            }
            if(sysctl.SpiRate(3, registers[0x14 / 4]) == 0)
            {
                return 0;
            }
            uint value = 0;
            for(int n = 0; n < width; n++)
            {
                value = (value << 8) | flash[offset + n];
            }
            return value;
        }

        private void RejectWrite(long offset)
        {
            this.Log(LogLevel.Error, "Unsupported SPI3 write at 0x{0:x}", offset);
        }

        private static bool IsRegister(long offset)
        {
            switch(offset)
            {
                case 0x00: case 0x04: case 0x08: case 0x10: case 0x14:
                case 0x18: case 0x1c: case 0x2c: case 0x4c: case 0x50:
                case 0x54: case 0xf0: case 0xf4: case 0xfc: case 0x100:
                case 0x104: case 0x108: case 0x10c: case 0x114: case 0x118:
                    return true;
                default:
                    return false;
            }
        }

        private readonly CubeSysctl sysctl;
        private readonly uint[] registers = new uint[0x11c / 4];
        private readonly List<uint> tx = new List<uint>();
        private bool judge;
        private byte status1;
        private byte status2;
        private byte opcode;
        private uint cursor;
        private int remaining;
        private readonly byte[] flash = new byte[16 * 1024 * 1024];
    }
}
