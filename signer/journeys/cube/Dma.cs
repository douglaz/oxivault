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

    public sealed class CubeDma : IQuadWordPeripheral, IKnownSize, INumberedGPIOOutput
    {
        public CubeDma(IMachine machine, CubeSysctl sysctl)
        {
            bus = machine.GetSystemBus(this);
            this.sysctl = sysctl;
            var irqs = new Dictionary<int, IGPIO>();
            for(int channel = 0; channel < 6; channel++)
            {
                irqs.Add(channel, new GPIO());
            }
            Connections = irqs;
            Reset();
        }

        public long Size => 0x700;
        public IReadOnlyDictionary<int, IGPIO> Connections { get; }

        public void Attach(ulong address, uint receive, uint transmit, ICubeDmaPort peripheral)
        {
            endpoints.Add(address, (peripheral, receive, transmit));
        }

        public void Reset()
        {
            enabled = 0;
            config = 0;
            Array.Clear(registers, 0, registers.Length);
            for(int n = 0; n < 6; n++)
            {
                registers[At(n, 0x90)] = ulong.MaxValue;
                Connections[n].Unset();
            }
        }

        public ulong ReadQuadWord(long offset)
        {
            switch(offset)
            {
                case 0x00: return 0;
                case 0x08: return 0x3130322a;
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
                    registers[At(channel, 0x88)] &= ~value;
                    UpdateInterrupt(channel);
                    return;
                }
                if(offset % 0x100 != 0x88 && offset % 0x100 != 0x30 && (enabled & (1u << channel)) == 0)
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
            if(count == 0 || count > 0x400000 || width > 8 || width != (1 << (int)((ctl >> 11) & 7))
                || type > 2 || registers[At(channel, 0x28)] != 0)
            {
                this.Log(LogLevel.Error, "Unsupported DMAC block on channel {0}", channel);
                enabled &= ~(1u << channel);
                return;
            }
            while(completed < count)
            {
                if(type == 2 && !Ready(source, (int)((cfg >> 39) & 15), false)
                    || type == 1 && !Ready(target, (int)((cfg >> 44) & 15), true))
                {
                    return;
                }
                switch(width)
                {
                    case 1: bus.WriteByte(target, bus.ReadByte(source)); break;
                    case 2: bus.WriteWord(target, bus.ReadWord(source)); break;
                    case 4: bus.WriteDoubleWord(target, bus.ReadDoubleWord(source)); break;
                    case 8: bus.WriteQuadWord(target, bus.ReadQuadWord(source)); break;
                }
                source += (ctl & 0x10) == 0 ? (uint)width : 0;
                target += (ctl & 0x40) == 0 ? (uint)width : 0;
                completed++;
            }
            enabled &= ~(1u << channel);
            registers[At(channel, 0x88)] |= registers[At(channel, 0x80)] & 3;
            UpdateInterrupt(channel);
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

        private void UpdateInterrupt(int channel)
        {
            Connections[channel].Set((config & 2) != 0
                && (registers[At(channel, 0x88)] & registers[At(channel, 0x90)]) != 0);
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
                case 0x00: case 0x08: case 0x10: case 0x18: case 0x20: case 0x28:
                case 0x30: case 0x80: case 0x88: case 0x90: case 0x98:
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
