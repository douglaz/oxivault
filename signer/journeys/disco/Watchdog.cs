using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Time;

namespace Antmicro.Renode.Peripherals.Timers
{
    // The independent watchdog of RM0386, and the bit in RCC_CSR that says after a reset that it was the cause.
    public class DiscoWatchdog : IDoubleWordPeripheral, IKnownSize
    {
        public DiscoWatchdog(IMachine machine, ulong frequency)
        {
            this.machine = machine;
            timer = new LimitTimer(machine.ClockSource, frequency, this, "watchdog", 4096, Direction.Descending,
                workMode: WorkMode.OneShot, eventEnabled: true);
            timer.LimitReached += () =>
            {
                this.Log(LogLevel.Warning, "Watchdog reset triggered!");
                flag = true;
                machine.RequestReset();
            };
            Reset();
        }

        // Once the machine has its other parts.
        public void Flag(IBusPeripheral rcc)
        {
            var bus = machine.GetSystemBus(this);
            bus.SetHookAfterPeripheralRead<uint>(rcc, (value, offset) => offset == Status && flag ? value | IsCause : value);
            bus.SetHookBeforePeripheralWrite<uint>(rcc, (value, offset) =>
            {
                if(offset == Status && (value & Forget) != 0)
                {
                    flag = false;
                }
                return value;
            });
        }

        public long Size => 0x400;

        // The longest time without food, in milliseconds.
        public int Hungry { get; set; }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 4: return prescaler;
                case 8: return reload;
                default: return 0; // No change of a setting is on its way.
            }
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0)
            {
                open = value == 0x5555;
                var now = machine.ElapsedVirtualTime.TimeElapsed.TotalMilliseconds;
                if(value == 0xCCCC)
                {
                    timer.Enabled = true;
                    fed = now;
                }
                if(value == 0xAAAA)
                {
                    Hungry = System.Math.Max(Hungry, (int)(now - fed));
                    fed = now;
                }
                if(value == 0xCCCC || value == 0xAAAA)
                {
                    timer.Limit = reload + 1;
                    timer.ResetValue();
                }
            }
            else if(!open)
            {
                this.Log(LogLevel.Error, "Write to 0x{0:X} without a key", offset);
            }
            else if(offset == 4)
            {
                prescaler = value & 7;
                timer.Divider = 4ul << (int)(prescaler < 6 ? prescaler : 6);
            }
            else if(offset == 8)
            {
                reload = value & 0xFFF;
            }
        }

        // The flag stays: it is the reset that it speaks of.
        public void Reset()
        {
            timer.Reset();
            timer.Divider = 4;
            prescaler = 0;
            reload = 0xFFF;
            open = false;
        }

        private const long Status = 0x74;
        private const uint IsCause = 1u << 29;
        private const uint Forget = 1u << 24;

        private readonly IMachine machine;
        private readonly LimitTimer timer;
        private uint prescaler, reload;
        private double fed;
        private bool open, flag;
    }
}
