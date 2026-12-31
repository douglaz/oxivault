using System;
using System.Buffers.Binary;
using System.Security.Cryptography;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;

namespace Antmicro.Renode.Peripherals.Miscellaneous
{
    public sealed class CubeSha : IDoubleWordPeripheral, IKnownSize
    {
        public long Size => 0x38;

        public void Reset()
        {
            blocks = 0;
            used = 0;
            control = 0;
            input = Array.Empty<byte>();
            result = new byte[32];
        }

        public uint ReadDoubleWord(long offset)
        {
            if(offset >= 0 && offset < 0x20 && (offset & 3) == 0)
            {
                return BinaryPrimitives.ReadUInt32LittleEndian(result.AsSpan(28 - (int)offset, 4));
            }
            switch(offset)
            {
                case 0x28: return blocks | ((uint)(used / 64) << 16);
                case 0x2c: return control | (input.Length != 0 && used == input.Length ? 1u : 0u);
                case 0x34: return 0; // Words are consumed synchronously.
                default:
                    this.Log(LogLevel.Error, "SHA read at unsupported offset 0x{0:x}", offset);
                    return 0;
            }
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            switch(offset)
            {
                case 0x20 when used < input.Length:
                    var word = input.AsSpan(used, 4);
                    if((control & 0x10000) != 0)
                    {
                        BinaryPrimitives.WriteUInt32LittleEndian(word, value);
                    }
                    else
                    {
                        BinaryPrimitives.WriteUInt32BigEndian(word, value);
                    }
                    used += 4;
                    if(used == input.Length)
                    {
                        Finish();
                    }
                    return;
                case 0x28 when (value & 0xffff0000) == 0:
                    blocks = value;
                    return;
                case 0x2c when (value & ~0x10001u) == 0:
                    control = value & 0x10000;
                    if((value & 1) != 0)
                    {
                        input = new byte[blocks * 64];
                        used = 0;
                        Array.Clear(result, 0, result.Length);
                    }
                    return;
                case 0x34 when value == 0:
                    return;
                default:
                    this.Log(LogLevel.Error, "SHA write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
                    return;
            }
        }

        private void Finish()
        {
            // The SDK supplies the final SHA-256 padding. Check it before asking
            // the library to hash the original message and apply its own padding.
            ulong bits = BinaryPrimitives.ReadUInt64BigEndian(input.AsSpan(used - 8));
            if((bits & 7) == 0 && bits / 8 < (ulong)(used - 8))
            {
                int length = (int)(bits / 8);
                if(input[length] == 0x80 && used - length <= 72
                    && input.AsSpan(length + 1, used - length - 9).IndexOfAnyExcept((byte)0) < 0)
                {
                    using(var sha = SHA256.Create())
                    {
                        result = sha.ComputeHash(input, 0, length);
                    }
                    return;
                }
            }
            this.Log(LogLevel.Error, "SHA input does not have whole-message SHA-256 padding");
        }

        private uint blocks;
        private uint control;
        private int used;
        private byte[] input = Array.Empty<byte>();
        private byte[] result = new byte[32];
    }
}
