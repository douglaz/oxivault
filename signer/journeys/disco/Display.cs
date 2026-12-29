using System;
using System.Collections.Generic;
using System.IO;
using System.Text;

using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Peripherals.Bus;
using Antmicro.Renode.Peripherals.GPIOPort;
using Antmicro.Renode.Peripherals.Miscellaneous;

namespace Antmicro.Renode.Peripherals.Video
{
    // RM0386 DSI packet FIFO and wrapper; the LTDC renders the transmitted pixels.
    public class DiscoDsi : IDoubleWordPeripheral, IKnownSize, IGPIOReceiver
    {
        public DiscoDsi(STM32LTDC ltdc, DiscoFmc fmc, DiscoResetPort resetPort)
        {
            this.ltdc = ltdc;
            this.fmc = fmc;
            this.resetPort = resetPort;
            ltdc.FrameRendered += Capture;
        }

        public long Size => 0x434;

        // Renode drops the frame callback when it restores a checkpoint.
        public void AttachCapture()
        {
            ltdc.FrameRendered -= Capture;
            ltdc.FrameRendered += Capture;
        }

        // Reads the glass does not answer, or answers with a number nobody knows: "DB,DA".
        public string Silent { get; set; } = "";
        public string Strange { get; set; } = "";
        // Our images follow ST's driver to the letter. Specter's release skips the second reset.
        public bool Strict { get; set; }

        public void SetPanel(string panel)
        {
            if(panel != "otm8009a" && panel != "nt35510")
            {
                throw new ArgumentException("Unknown panel setting");
            }
            this.panel = panel;
            ResetPanel();
        }

        public void SavePicture(string path)
        {
            lock(frameLock)
            {
                if(frame == null)
                {
                    this.Log(LogLevel.Error, "The panel has received no frame");
                    return;
                }
                using(var file = File.Create(path))
                {
                    var header = Encoding.ASCII.GetBytes($"P6\n{width} {height}\n255\n");
                    file.Write(header, 0, header.Length);
                    file.Write(frame, 0, frame.Length);
                }
            }
        }

        public void OnGPIO(int number, bool value)
        {
            if(!value)
            {
                ResetPanel();
            }
        }

        public uint ReadDoubleWord(long offset)
        {
            switch(offset)
            {
                case 0x00: return 0x31333000; // DSI host version 1.30
                case 0x70:
                    if(response.Count > 0)
                    {
                        return response.Dequeue();
                    }
                    this.Log(LogLevel.Error, "Read from empty DSI payload FIFO");
                    return 0;
                case 0x74: return 5u | (response.Count == 0 ? 16u : 0u);
                case 0xB0: return 0x1538; // PHY lanes stopped and out of ULPS
                case 0xBC: case 0xC0: return 0;
                case 0x40C:
                    var control = registers[0x430 / 4];
                    return ((control & (1 << 24)) == 0 ? 0u : 1u << 12)
                         | ((control & 1) == 0 ? 0u : 1u << 8);
            }
            if(Writable(offset))
            {
                return registers[offset / 4];
            }
            this.Log(LogLevel.Error, "Unsupported DSI read at 0x{0:X}", offset);
            return 0;
        }

        public void WriteDoubleWord(long offset, uint value)
        {
            switch(offset)
            {
                case 0x6C: Send(value); return;
                case 0x70:
                    for(var i = 0; i < 4; i++)
                    {
                        payload.Add((byte)(value >> (i * 8)));
                    }
                    return;
            }
            if(Writable(offset))
            {
                registers[offset / 4] = value;
                return;
            }
            this.Log(LogLevel.Error, "Unsupported DSI write at 0x{0:X}", offset);
        }

        public void Reset()
        {
            Array.Clear(registers, 0, registers.Length);
            payload.Clear();
            response.Clear();
            ResetPanel();
        }

        private static bool Writable(long offset)
        {
            return (offset & 3) == 0 &&
                   (((offset >= 4 && offset <= 0x18) || (offset >= 0x2C && offset <= 0x68)) || (offset >= 0x90 && offset <= 0xAC)
                    || offset == 0xC4 || offset == 0xC8 || offset == 0x100
                    || (offset >= 0x400 && offset <= 0x408) || offset == 0x410
                    || (offset >= 0x418 && offset <= 0x428) || offset == 0x430);
        }

        private void Send(uint header)
        {
            var type = header & 0x3F;
            var command = (byte)(header >> 8);
            var argument = (byte)(header >> 16);
            if((header & 0xC0) != 0 || (registers[1] & 1) == 0 ||
               (registers[0x404 / 4] & 8) == 0)
            {
                this.Log(LogLevel.Error, "DSI packet 0x{0:X} without channel 0 enabled", header);
                return;
            }
            switch(type)
            {
                case 0x37: // Set maximum return packet size
                    replyLength = command | (argument << 8);
                    return;
                case 0x14: case 0x06:
                    Identify(command);
                    return;
                case 0x05: case 0x15: case 0x13: case 0x23:
                    Command(command, new[] { argument });
                    return;
                case 0x29: case 0x39:
                    var length = command | (argument << 8);
                    if(length > 0 && payload.Count >= length && payload.Count - length < 4)
                    {
                        Command(payload[0], payload.GetRange(1, length - 1).ToArray());
                    }
                    else
                    {
                        this.Log(LogLevel.Error, "DSI packet length {0}, FIFO has {1} bytes", length, payload.Count);
                    }
                    payload.Clear();
                    return;
                default:
                    this.Log(LogLevel.Error, "Unsupported DSI packet type 0x{0:X}", type);
                    return;
            }
        }

        private void Identify(byte command)
        {
            if((registers[0x2C / 4] & 4) == 0)
            {
                this.Log(LogLevel.Error, "DSI read without bus turnaround");
                return;
            }
            identified = true;
            var name = command.ToString("X2");
            response.Clear();
            if(Silent.Contains(name))
            {
                return;
            }
            uint value;
            switch(command)
            {
                // The ST BSP distinguishes the two glass assemblies by the first byte of A1.
                case 0xA1: value = panel == "otm8009a" ? 0x09808B01u : 0u; break;
                case 0xDA: value = panel == "nt35510" ? 0u : 0x40u; break;
                case 0xDB: value = panel == "nt35510" ? 0x80u : 0u; break;
                case 0xDC: value = 0; break;
                default:
                    this.Log(LogLevel.Error, "Unsupported DSI panel read 0x{0:X}", command);
                    return;
            }
            response.Enqueue(Strange.Contains(name) ? 0xFFu : value);
            for(var i = 4; i < Math.Min(replyLength, 16); i += 4)
            {
                response.Enqueue(0);
            }
        }

        private void Command(byte command, byte[] data)
        {
            if(foreign)
            {
                return;
            }
            if(command == 0xFF && data.Length >= 2 && data[0] == 0x80 && data[1] == 0x09)
            {
                SetVendorSequence("otm8009a");
                return;
            }
            if(command == 0xF0 && data.Length == 5 && data[0] == 0x55 && data[1] == 0xAA &&
               data[2] == 0x52 && data[3] == 0x08)
            {
                SetVendorSequence("nt35510");
                return;
            }
            switch(command)
            {
                case 0x00: break;
                case 0x01: ResetPanel(); break;
                case 0x10: awake = false; displayOn = false; break;
                case 0x11: awake = true; break;
                case 0x28: displayOn = false; break;
                case 0x29:
                    if(!awake || !vendorSequence || !colorMode)
                    {
                        this.Log(LogLevel.Error, "Display on without panel setup, sleep out and color mode: {0}/{1}/{2}", vendorSequence, awake, colorMode);
                        break;
                    }
                    displayOn = true;
                    break;
                case 0x3A:
                    colorMode = data.Length == 1 && (data[0] == 0x55 || data[0] == 0x77);
                    if(!colorMode)
                    {
                        this.Log(LogLevel.Error, "Unsupported panel pixel format");
                    }
                    break;
                case 0x2A: case 0x2B: case 0x2C: case 0x35: case 0x36:
                case 0x51: case 0x53: case 0x55: case 0x5E:
                    break;
                default:
                    if(!vendorSequence || !(panel == "otm8009a" ? OtmRegisters : NtRegisters).Contains(command))
                    {
                        this.Log(LogLevel.Error, "Unsupported {0} panel command 0x{1:X}", panel, command);
                    }
                    break;
            }
        }

        private void SetVendorSequence(string target)
        {
            if(panel != target)
            {
                if(!Strict)
                {
                    // Specter's bootloader sets up the older glass, asks which one it is, and resets it.
                    foreign = true;
                    return;
                }
                this.Log(LogLevel.Error, "Panel {0} received setup for {1}", panel, target);
                return;
            }
            if(Strict && (identified || resetPort.OpenDrain(7) != (panel == "otm8009a")))
            {
                this.Log(LogLevel.Error, "Panel {0} set up without the reset of ST's driver", panel);
            }
            vendorSequence = true;
        }

        private void Capture(byte[] pixels)
        {
            if(!displayOn || !fmc.Ready || (registers[0x404 / 4] & 8) == 0 ||
               ltdc.Width == 0 || ltdc.Height == 0)
            {
                return;
            }
            lock(frameLock)
            {
                width = ltdc.Width;
                height = ltdc.Height;
                if(frame == null || frame.Length != width * height * 3)
                {
                    frame = new byte[width * height * 3];
                }
                for(int i = 0, j = 0; i < pixels.Length; i += 4, j += 3)
                {
                    // Renode RGBX8888 uses little-endian packed words (X, B, G, R).
                    frame[j] = pixels[i + 3];
                    frame[j + 1] = pixels[i + 2];
                    frame[j + 2] = pixels[i + 1];
                }
            }
        }

        private void ResetPanel()
        {
            displayOn = awake = vendorSequence = colorMode = identified = foreign = false;
            lock(frameLock)
            {
                frame = null;
            }
        }

        private static readonly HashSet<byte> OtmRegisters = new HashSet<byte>
            { 0xB3, 0xC0, 0xC1, 0xC4, 0xC5, 0xC6, 0xCB, 0xCC, 0xCE, 0xCF, 0xD8, 0xD9, 0xE1, 0xE2, 0xF5, 0xFF };
        private static readonly HashSet<byte> NtRegisters = new HashSet<byte>
            { 0xB0, 0xB1, 0xB2, 0xB3, 0xB5, 0xB6, 0xB7, 0xB8, 0xB9, 0xBA, 0xBC, 0xBD, 0xBE, 0xBF, 0xC7, 0xCC, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xF0, 0xFF };
        private readonly uint[] registers = new uint[0x434 / 4];
        private readonly List<byte> payload = new List<byte>();
        private readonly Queue<uint> response = new Queue<uint>();
        private readonly object frameLock = new object();
        private readonly STM32LTDC ltdc;
        private readonly DiscoFmc fmc;
        private readonly DiscoResetPort resetPort;
        private string panel = "otm8009a";
        private bool displayOn, awake, vendorSequence, colorMode, identified, foreign;
        private int replyLength = 1, width, height;
        private byte[] frame;
    }
}

namespace Antmicro.Renode.Peripherals.GPIOPort
{
    // The bundled port forgets OTYPER.
    [AllowedTranslations(AllowedTranslation.WordToDoubleWord)]
    public class DiscoResetPort : STM32_GPIOPort, IDoubleWordPeripheral
    {
        public DiscoResetPort(IMachine machine, uint numberOfAFs = 16) : base(machine, numberOfAFs: numberOfAFs)
        {
        }

        public bool OpenDrain(int pin)
        {
            return (outputType & (1u << pin)) != 0;
        }

        public new uint ReadDoubleWord(long offset)
        {
            return offset == 4 ? outputType : base.ReadDoubleWord(offset);
        }

        public new void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 4)
            {
                outputType = value;
            }
            base.WriteDoubleWord(offset, value);
        }

        public override void Reset()
        {
            base.Reset();
            outputType = 0;
        }

        private uint outputType;
    }
}
