using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.Miscellaneous;
using Antmicro.Renode.Time;

namespace Antmicro.Renode.Peripherals.Timers
{
    public sealed class CubeWatchdog : IDoubleWordPeripheral, IKnownSize
    {
        public CubeWatchdog(IMachine machine, CubeSysctl sysctl, int index)
        {
            this.sysctl = sysctl;
            clock = machine;
            this.index = index;
            timer = new LimitTimer(machine.ClockSource, 1, this, "watchdog", 65536,
                Direction.Descending, workMode: WorkMode.OneShot, eventEnabled: true);
            timer.LimitReached += Expired;
            sysctl.WatchdogClockChanged += UpdateClock;
        }

        public long Size => 0x18;
        public GPIO IRQ { get; } = new GPIO();

        // The longest time without food, in milliseconds.
        public int Hungry { get; set; }

        public void Reset()
        {
            control = timeout = 0;
            interrupt = false;
            timer.Reset();
            IRQ.Unset();
        }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 0: return control;
                case 4: return timeout;
                case 8: return (uint)timer.Value;
                case 0x10: return interrupt ? 1u : 0u;
                case 0x14:
                    interrupt = false;
                    IRQ.Unset();
                    return 0;
                default:
                    this.Log(LogLevel.Error, "Watchdog read at unsupported offset 0x{0:x}", offset);
                    return 0;
            }
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            switch(offset)
            {
                case 0 when value <= 3:
                    bool alreadyRunning = (control & 1) != 0;
                    control = (control & 1) | value;
                    if(!alreadyRunning && (control & 1) != 0)
                    {
                        Reload(timeout >> 4);
                    }
                    return;
                case 4 when value <= 0xff:
                    timeout = value;
                    return;
                case 0x0c when value == 0x76:
                    if((control & 1) != 0)
                    {
                        Hungry = System.Math.Max(Hungry, (int)(Now - fed));
                        Reload(timeout & 15);
                    }
                    return;
                default:
                    this.Log(LogLevel.Error, "Watchdog write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
                    return;
            }
        }

        private void Reload(uint top)
        {
            fed = Now;
            timer.Limit = 1uL << (16 + (int)top);
            timer.ResetValue();
            UpdateClock();
        }

        private void UpdateClock()
        {
            ulong rate = sysctl.WatchdogRate(index);
            if(rate != 0)
            {
                timer.Frequency = rate;
            }
            timer.Enabled = rate != 0 && (control & 1) != 0;
        }

        private void Expired()
        {
            if((control & 2) != 0 && !interrupt)
            {
                interrupt = true;
                IRQ.Set();
                Reload(timeout & 15);
                return;
            }
            this.Log(LogLevel.Info, "Watchdog {0} reset", index);
            sysctl.Restart(4u << index);
        }

        private double Now => clock.ElapsedVirtualTime.TimeElapsed.TotalMilliseconds;

        private readonly IMachine clock;
        private double fed;
        private readonly CubeSysctl sysctl;
        private readonly int index;
        private readonly LimitTimer timer;
        private bool interrupt;
        private uint control, timeout;
    }
}
