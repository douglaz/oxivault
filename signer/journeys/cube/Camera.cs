using System;
using System.IO;
using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Timers;
using Antmicro.Renode.Time;

namespace Antmicro.Renode.Peripherals.Video
{
    public sealed class CubeCamera : IDoubleWordPeripheral, IKnownSize
    {
        public CubeCamera(IMachine machine, CubePins pins)
        {
            bus = machine.GetSystemBus(this);
            this.pins = pins;
            IRQ = new GPIO();
            frames = new LimitTimer(machine.ClockSource, 1000, this, "camera frames", 33,
                Direction.Descending, workMode: WorkMode.Periodic, eventEnabled: true);
            frames.LimitReached += Frame;
        }

        public long Size => 0x2c;
        public GPIO IRQ { get; }
        public int Captured { get; private set; }
        public bool Powered => (regs[4] & 0x01010100) == 0x00010100;

        public void LoadRgb(string path, int width, int height)
        {
            byte[] bytes = File.ReadAllBytes(path);
            if(width < 1 || width > 640 || height < 1 || height > 480 || bytes.Length != width * height * 3)
            {
                throw new ArgumentException("Expected packed RGB888 camera pixels");
            }
            picture = bytes;
            sourceWidth = width;
            sourceHeight = height;
        }

        public void SetSilent(bool value)
        {
            silence = value;
        }

        public void Reset()
        {
            Array.Clear(regs, 0, regs.Length);
            frames.Reset();
            Captured = 0;
            RequestInterrupt();
        }

        public uint ReadDoubleWord(long offset)
        {
            if(offset >= 0 && offset < Size && offset % 4 == 0)
            {
                return regs[offset / 4];
            }
            this.Log(LogLevel.Error, "DVP read at unsupported offset 0x{0:x}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 0x20 && (value & ~0x03030303u) == 0)
            {
                uint writeMask = (value >> 1) & 0x01010101;
                uint state = regs[8];
                state &= ~(writeMask & value & 0x0101); // Acknowledge pending frame interrupts.
                if((writeMask & CaptureEnable) != 0)
                {
                    state = (state & ~CaptureEnable) | (value & CaptureEnable);
                }
                if((writeMask & 0x01000000) != 0)
                {
                    this.Log(LogLevel.Error, "DVP SCCB master transfer requires separate SCCB wiring");
                }
                regs[8] = state;
            }
            else if(offset >= 0 && offset < Size && offset % 4 == 0 && offset != 0x20)
            {
                regs[offset / 4] = value;
            }
            else
            {
                this.Log(LogLevel.Error, "DVP write 0x{0:x} at unsupported offset 0x{1:x}", value, offset);
            }
            frames.Enabled = Powered;
            RequestInterrupt();
        }

        private void Frame()
        {
            if(silence || !HasCameraPins())
            {
                return;
            }
            if((regs[8] & CaptureEnable) != 0 || (regs[0] & 0x10) != 0)
            {
                if(WriteFrame())
                {
                    regs[8] |= 0x0100;
                    Captured++;
                }
                regs[8] &= ~CaptureEnable;
            }
            else
            {
                regs[8] |= 1;
            }
            RequestInterrupt();
        }

        private bool HasCameraPins() =>
            pins.Function(42) == 133 && pins.Function(43) == 135 && pins.Function(44) == 134
            && pins.Function(45) == 136 && pins.Function(46) == 132 && pins.Function(47) == 137;

        private bool WriteFrame()
        {
            uint format = regs[0] & 0x600;
            int width = (int)((regs[0] >> 12) & 255) * ((regs[0] & 0x100) == 0 ? 8 : 32);
            int height = (int)((regs[0] >> 20) & 1023);
            uint address = regs[10];
            uint physical = address & 0x0fffffff;
            if(width < 2 || width > 640 || height < 1 || height > 480 || (regs[0] & 0x0c) != 8
                || format == 0x400 || (address >> 28 != 4 && address >> 28 != 8)
                || (address & 3) != 0 || physical + width * height * 2 > 0x600000)
            {
                this.Log(LogLevel.Error, "Unsupported DVP capture {0}x{1} at 0x{2:x}", width, height, address);
                return false;
            }
            for(int y = 0; y < height; y++)
            {
                for(int x = 0; x < width; x += 2)
                {
                    uint pair = (Sample(x, y, width, height) << 16) | Sample(x + 1, y, width, height);
                    bus.WriteDoubleWord(address + (uint)((y * width + x) * 2), pair);
                }
            }
            return true;
        }

        private uint Sample(int x, int y, int width, int height)
        {
            if(picture == null)
            {
                return 0xffff; // A white scene when no picture was supplied.
            }
            int at = (y * sourceHeight / height * sourceWidth + x * sourceWidth / width) * 3;
            return ((uint)(picture[at] & 0xf8) << 8) | ((uint)(picture[at + 1] & 0xfc) << 3)
                | ((uint)picture[at + 2] >> 3);
        }

        private void RequestInterrupt()
        {
            IRQ.Set((regs[0] & 1) != 0 && (regs[8] & 1) != 0
                || (regs[0] & 2) != 0 && (regs[8] & 0x100) != 0);
        }

        private const uint CaptureEnable = 0x10000;
        private readonly IBusController bus;
        private readonly CubePins pins;
        private readonly LimitTimer frames;
        private readonly uint[] regs = new uint[11];
        private bool silence;
        private byte[] picture;
        private int sourceWidth, sourceHeight;
    }
}
