using System;
using System.Collections.Generic;
using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.Miscellaneous;

namespace Antmicro.Renode.Peripherals.DMA
{
    public interface ICubeDmaPort : IBusPeripheral
    {
        bool CanRead { get; }
        bool CanWrite { get; }
    }

    public sealed class CubeDma : IQuadWordPeripheral, IKnownSize
    {
        public CubeDma(IMachine machine, CubeSysctl sysctl)
        {
            bus = machine.GetSystemBus(this);
            this.sysctl = sysctl;
            Reset();
        }

        public long Size => 0x700;

        public void Attach(ulong address, uint receive, uint transmit, ICubeDmaPort peripheral)
        {
            endpoints.Add(address, (peripheral, receive, transmit));
        }

        public void Reset()
        {
            enabled = 0;
            config = 0;
            Array.Clear(registers, 0, registers.Length);
        }

        public ulong ReadQuadWord(long offset)
        {
            switch(offset)
            {
                case 0x10: return config;
                case 0x18: Transfer(); return enabled;
                case 0x38: case 0x58: return 0;
            }
            if(IsChannelRegister(offset))
            {
                Transfer();
                return registers[offset / 8];
            }
            this.Log(LogLevel.Error, "DMAC read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteQuadWord(long offset, ulong value)
        {
            switch(offset)
            {
                case 0x10 when value <= 3:
                    config = value;
                    return;
                case 0x18 when (value & ~0x3f3fuL) == 0:
                    enabled = (enabled & ~(value >> 8)) | (value & (value >> 8) & 0x3f);
                    Transfer();
                    return;
                case 0x38:
                    // W1C common errors, which only arise on unfinished interfaces.
                    return;
                case 0x58 when value == 1:
                    Reset();
                    return;
            }
            if(IsChannelRegister(offset))
            {
                int channel = (int)(offset / 0x100) - 1;
                if(offset % 0x100 == 0x98)
                {
                    // The polled DMA path has no interrupt status to clear.
                    return;
                }
                if((enabled & (1u << channel)) == 0)
                {
                    registers[offset / 8] = value;
                    if(offset % 0x100 == 0x10)
                    {
                        registers[At(channel, 0x30)] = 0;
                    }
                    return;
                }
            }
            this.Log(LogLevel.Error, "DMAC write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
        }

        private void Transfer()
        {
            if((config & 1) == 0)
            {
                return;
            }
            for(int n = 0; n < 6; n++)
            {
                if((enabled & (1u << n)) != 0)
                {
                    TransferChannel(n);
                }
            }
        }

        private void TransferChannel(int channel)
        {
            ulong ctl = registers[At(channel, 0x18)];
            ulong cfg = registers[At(channel, 0x20)];
            ulong count = registers[At(channel, 0x10)] + 1;
            ref ulong completed = ref registers[At(channel, 0x30)];
            ref ulong source = ref registers[At(channel, 0x00)];
            ref ulong target = ref registers[At(channel, 0x08)];
            int width = 1 << (int)((ctl >> 8) & 7);
            uint type = (uint)((cfg >> 32) & 7);
            if(count == 0 || count > 0x400000 || width != 4 || ((ctl >> 11) & 7) != 2
                || (type != 1 && type != 2))
            {
                this.Log(LogLevel.Error, "Unsupported DMAC block on channel {0}", channel);
                enabled &= ~(1u << channel);
                return;
            }
            while(completed < count)
            {
                bool write = type == 1;
                if(!Ready(write ? target : source, (int)((cfg >> (write ? 44 : 39)) & 15), write))
                {
                    return;
                }
                bus.WriteDoubleWord(target, bus.ReadDoubleWord(source));
                source += (ctl & 0x10) == 0 ? 4u : 0;
                target += (ctl & 0x40) == 0 ? 4u : 0;
                completed++;
            }
            enabled &= ~(1u << channel);
        }

        private bool Ready(ulong address, int channel, bool write)
        {
            if(!endpoints.TryGetValue(address, out var endpoint) || channel >= 6
                || sysctl.DmaRequest(channel) != (write ? endpoint.transmit : endpoint.receive))
            {
                this.Log(LogLevel.Error, "DMAC channel {0} has no matching request at 0x{1:x}", channel, address);
                return false;
            }
            return write ? endpoint.port.CanWrite : endpoint.port.CanRead;
        }

        private static int At(int channel, int register) => (0x100 * (channel + 1) + register) / 8;

        private static bool IsChannelRegister(long offset)
        {
            if(offset < 0x100 || offset >= 0x700 || offset % 8 != 0)
            {
                return false;
            }
            switch(offset % 0x100)
            {
                case 0x00: case 0x08: case 0x10: case 0x18: case 0x20: case 0x98:
                    return true;
                default:
                    return false;
            }
        }

        private readonly IBusController bus;
        private readonly CubeSysctl sysctl;
        private readonly ulong[] registers = new ulong[0x700 / 8];
        private readonly Dictionary<ulong, (ICubeDmaPort port, uint receive, uint transmit)> endpoints
            = new Dictionary<ulong, (ICubeDmaPort, uint, uint)>();
        private ulong enabled;
        private ulong config;
    }
}
