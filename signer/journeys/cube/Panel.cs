using System;
using System.IO;
using System.Text;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Miscellaneous;
using Antmicro.Renode.Peripherals.Video;

namespace Antmicro.Renode.Peripherals.SPI
{
    public sealed class CubePanel : ICubeSpiTarget
    {
        public CubePanel(CubePins pins, CubeGpioHs gpio, CubeSysctl sysctl, CubeCamera camera)
        {
            this.camera = camera;
            this.pins = pins;
            this.gpio = gpio;
            this.sysctl = sysctl;
            Reset();
            sysctl.PowerLost += Reset;
            // Restarting the chip leaves the panel powered. Its reset line, or
            // command 0x01, clears it.
            gpio.Written += () =>
            {
                if(gpio.Drives(37, false))
                {
                    Reset();
                }
            };
        }

        public void ReceiveHalfCommand()
        {
            command = 0x2a;
            pending = 2;
            at = 2;
        }

        public void Reset()
        {
            Array.Clear(gram, 0, gram.Length);
            sleeping = true;
            enabled = false;
            inverted = false;
            rgb565 = false;
            direction = 0;
            command = 0;
            pending = 0;
            x0 = y0 = 0;
            x1 = Width - 1;
            y1 = Rows - 1;
            drawn = 0;
            half = false;
        }

        public uint Exchange(int select, int bits, int format, uint word, ulong clock)
        {
            if(select != 8 || format != 3 || bits % 8 != 0 || pins.Function(36) != 15
                || pins.Function(39) != 17 || !sysctl.DisplayBus || gpio.Drives(37, false))
            {
                this.Log(LogLevel.Error, "LCD transfer with invalid pin, mode or reset state");
                return 0;
            }
            camera.PanelMoves();
            bool data = gpio.Drives(38, true);
            if(!data && (!gpio.Drives(38, false) || bits != 8))
            {
                this.Log(LogLevel.Error, "LCD command without an eight-bit D/C-low transfer");
                return 0;
            }
            for(int shift = bits - 8; shift >= 0; shift -= 8)
            {
                byte value = (byte)(word >> shift);
                if(data)
                {
                    Data(value);
                }
                else
                {
                    Command(value);
                }
            }
            return 0;
        }

        public string Status() =>
            $"LCD MADCTL 0x{direction:x2}, window {x0},{y0} to {x1},{y1}, {drawn} pixels";

        public void SavePicture(string path)
        {
            if(sleeping || !enabled || drawn == 0)
            {
                this.Log(LogLevel.Error, "LCD has no visible frame");
                return;
            }
            using(var file = File.Create(path))
            {
                byte[] header = Encoding.ASCII.GetBytes("P6\n240 240\n255\n");
                file.Write(header, 0, header.Length);
                byte[] row = new byte[Width * 3];
                for(int screenY = 0; screenY < Width; screenY++)
                {
                    for(int screenX = 0; screenX < Width; screenX++)
                    {
                        // The square aperture covers rows 80 through 319; the
                        // glass is mounted a quarter turn from the panel axes.
                        int nativeX = screenY;
                        int nativeY = Rows - 1 - screenX;
                        ushort pixel = gram[nativeY * Width + nativeX];
                        if(!inverted)
                        {
                            pixel = (ushort)~pixel;
                        }
                        row[screenX * 3] = (byte)(((pixel >> 11) & 31) * 255 / 31);
                        row[screenX * 3 + 1] = (byte)(((pixel >> 5) & 63) * 255 / 63);
                        row[screenX * 3 + 2] = (byte)((pixel & 31) * 255 / 31);
                    }
                    file.Write(row, 0, row.Length);
                }
            }
        }

        private void Command(byte value)
        {
            if(pending != 0 || half)
            {
                this.Log(LogLevel.Error, "LCD command 0x{0:x2} interrupted data for 0x{1:x2}", value, command);
            }
            command = value;
            at = 0;
            switch(value)
            {
                case 0x13: break;
                case 0x01: Reset(); break;
                case 0x11: sleeping = false; break;
                case 0x21: inverted = true; break;
                case 0x28: enabled = false; break;
                case 0x29: enabled = !sleeping; break;
                case 0x2a: case 0x2b: pending = 4; break;
                case 0x2c:
                    x = x0;
                    y = y0;
                    if(sleeping || !rgb565)
                    {
                        this.Log(LogLevel.Error, "LCD RAM write while asleep or without RGB565");
                    }
                    break;
                case 0x36: case 0x3a: pending = 1; break;
                default:
                    this.Log(LogLevel.Error, "LCD unsupported command 0x{0:x2}", value);
                    break;
            }
        }

        private void Data(byte value)
        {
            if(pending != 0)
            {
                args[at++] = value;
                if(--pending == 0)
                {
                    Parameters();
                }
                return;
            }
            if(command != 0x2c || sleeping || !rgb565)
            {
                this.Log(LogLevel.Error, "LCD unexpected data 0x{0:x2} for command 0x{1:x2}", value, command);
                return;
            }
            if(half)
            {
                Pixel((ushort)((high << 8) | value));
            }
            else
            {
                high = value;
            }
            half = !half;
        }

        private void Parameters()
        {
            if(command == 0x36)
            {
                direction = args[0];
                return;
            }
            if(command == 0x3a)
            {
                rgb565 = (args[0] & 7) == 5;
                return;
            }
            if(command == 0x2a || command == 0x2b)
            {
                int first = (args[0] << 8) | args[1];
                int last = (args[2] << 8) | args[3];
                if(first > last || last >= Rows)
                {
                    this.Log(LogLevel.Error, "LCD invalid address window {0} through {1}", first, last);
                    return;
                }
                if(command == 0x2a)
                {
                    x0 = first;
                    x1 = last;
                }
                else
                {
                    y0 = first;
                    y1 = last;
                }
            }
        }

        private void Pixel(ushort value)
        {
            bool transpose = (direction & 0x20) != 0;
            bool mx = (direction & 0x40) != 0;
            bool my = (direction & 0x80) != 0;
            int column = transpose ? (my ? Width - 1 - y : y) : (mx ? Width - 1 - x : x);
            int row = transpose ? (mx ? Rows - 1 - x : x) : (my ? Rows - 1 - y : y);
            if((uint)column >= Width || (uint)row >= Rows)
            {
                this.Log(LogLevel.Error, "LCD pixel outside the controller at {0},{1}", column, row);
                return;
            }
            if((direction & 8) != 0)
            {
                value = (ushort)(((value & 31) << 11) | (value & 0x7e0) | (value >> 11));
            }
            gram[row * Width + column] = value;
            drawn++;
            if(++x > x1)
            {
                x = x0;
                if(++y > y1)
                {
                    y = y0;
                }
            }
        }

        private const int Width = 240;
        private const int Rows = 320;
        private readonly ushort[] gram = new ushort[Width * Rows];
        private readonly byte[] args = new byte[4];
        private readonly CubeCamera camera;
        private readonly CubePins pins;
        private readonly CubeGpioHs gpio;
        private readonly CubeSysctl sysctl;
        private byte direction, command, high;
        private bool sleeping, enabled, inverted, rgb565, half;
        private int pending, at, x0, x1, y0, y1, x, y, drawn;
    }
}
