using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;

using Antmicro.Renode.Core;
using Antmicro.Renode.Logging;
using Antmicro.Renode.Time;

namespace Antmicro.Renode.Peripherals.UART
{
    // GM65 bar code reader: its serial protocol and the settings a driver depends on, from the maker's manual
    // of 2016, with 0x13 and 0xE2 from Specter's driver. It has its own power, so a reset of the board leaves it as it is.
    public class DiscoScannerUart : STM32_UART
    {
        public DiscoScannerUart(IMachine machine) : base(machine, 84000000)
        {
            this.machine = machine;
            Attach();
            State("factory");
        }

        // A snapshot of the board does not keep this.
        public void Attach()
        {
            CharReceived -= Receive;
            CharReceived += Receive;
        }

        // As it comes out of the box, or as Specter's release leaves it.
        public void State(string name)
        {
            Array.Clear(zone, 0, zone.Length);
            zone[0x0B] = 0x3C;
            zone[0x2A] = 0x39;
            zone[0x2B] = 0x01;
            zone[0x3F] = 0x01;
            zone[0x60] = 0x01;
            zone[0xE0] = 0x05;
            zone[0xE2] = 0x82;
            if(name == "factory")
            {
                baud = 9600;
                zone[0x00] = 0xD6; // reads all the time
                zone[0x05] = 0x0A;
                zone[0x06] = 0x1E;
                zone[0x0D] = 0x01; // answers on the serial line, but codes go to USB
                zone[0x2C] = 0x05;
            }
            else if(name == "specter")
            {
                baud = 115200;
                zone[0x00] = 0xD1;
                zone[0x05] = 0x01;
                zone[0x13] = 0x85;
                zone[0x2C] = 0x01;
            }
            else
            {
                throw new ArgumentException("Unknown scanner state");
            }
            armed = false;
        }

        public void SetBaud(int value)
        {
            baud = value;
        }

        // A scanner that keeps its speed whatever it is told.
        public bool OneSpeed { get; set; }
        public int Saves { get; private set; }
        public int CurrentBaud => baud;
        // The settings as "address=value", for a comparison of two drivers.
        public string Settings => String.Join(" ", new[] { 0x00, 0x05, 0x06, 0x0D, 0x13, 0x2C, 0x3F }
            .Select(address => $"{address:X2}={zone[address]:X2}")) + $" armed={armed} baud={baud} saves={Saves}";

        // One code in front of the reader.
        public void SendText(string text, int byteDelayMs = 0)
        {
            if(!Read(text, byteDelayMs))
            {
                this.Log(LogLevel.Error, "Scanner data requested without a trigger at the current baud");
            }
        }

        public void SendGarbage()
        {
            if(!Reading())
            {
                this.Log(LogLevel.Error, "Scanner data requested without a trigger at the current baud");
                return;
            }
            armed = false;
            Enqueue(new byte[] { 0x41, 0xFF, 0x0D }, 2000);
        }

        // Another screen shows the lines of a file as codes, each for some time, over and over.
        public void Show(string path, int millisecondsPerCode)
        {
            shown = File.ReadAllLines(path);
            period = millisecondsPerCode;
            showing++;
            Step(showing, 0);
        }

        public void Hide()
        {
            showing++;
        }

        public override void Reset()
        {
            base.Reset();
            buffer.Clear();
        }

        private void Step(int show, long tick)
        {
            // A read takes a tenth of a second at least, and needs the same picture for all of it.
            const int Look = 50;
            machine.ScheduleAction(TimeInterval.FromMilliseconds(Look), _ =>
            {
                if(show != showing)
                {
                    return;
                }
                var time = tick * Look;
                if(time % period >= 100)
                {
                    Read(shown[(time / period) % shown.Length], 0);
                }
                Step(show, tick + 1);
            });
        }

        private bool Reading()
        {
            if(!SameBaud() || (zone[0x3F] & 1) == 0)
            {
                return false;
            }
            var now = Now();
            switch(zone[0] & 3)
            {
                case 1: return armed && (zone[6] == 0 || now - since < zone[6] * 100);
                case 2: return now - lastRead >= zone[5] * 100;
                default: return false;
            }
        }

        private bool Read(string text, int byteDelayMs)
        {
            if(!Reading())
            {
                return false;
            }
            var now = Now();
            if((zone[0x13] & 0x80) != 0 && text == lastText && now - lastRead < (zone[0x13] & 0x7F) * 1000)
            {
                return true;
            }
            lastText = text;
            lastRead = now;
            armed = false;
            if((zone[0x0D] & 3) != 0)
            {
                this.Log(LogLevel.Info, "The code went to USB");
                return true;
            }
            var tail = (zone[0x60] & 1) == 0 ? "" : "\r";
            Enqueue(Encoding.UTF8.GetBytes(text + tail), byteDelayMs * 1000);
            return true;
        }

        private double Now()
        {
            return machine.ElapsedVirtualTime.TimeElapsed.TotalMilliseconds;
        }

        private bool SameBaud()
        {
            // The UART model has one fixed input clock, while the vendor image uses APB2 at 90 MHz.
            return baud > 0 && Math.Abs((long)BaudRate - baud) * 10 < baud;
        }

        private void Receive(byte value)
        {
            if(!SameBaud())
            {
                buffer.Clear();
                return;
            }
            if(buffer.Count == 0 && value != 0x7E)
            {
                return; // Other scanner protocols produce no GM65 response.
            }
            buffer.Add(value);
            if(buffer.Count < 4 || buffer.Count < 8 + buffer[3])
            {
                return;
            }
            var command = buffer.ToArray();
            buffer.Clear();
            var end = command.Length;
            var op = command[2];
            var plain = command[end - 2] == 0xAB && command[end - 1] == 0xCD;
            var save = op == 9 && command[end - 2] == 0xDE && command[end - 1] == 0xC8;
            if(command[1] != 0 || command[4] != 0 || !(plain || save) || op < 7 || op > 9)
            {
                this.Log(LogLevel.Error, "Malformed GM65 command");
                return;
            }
            var address = command[5];
            byte answer = 0;
            if(op == 7)
            {
                answer = zone[address];
            }
            else if(op == 9)
            {
                Saves++;
            }
            else
            {
                Set(address, command);
            }
            Enqueue(new byte[] { 2, 0, 0, 1, answer, 0x33, 0x31 }, 0);
        }

        private void Set(byte address, byte[] command)
        {
            if(address == 0x2A && command[3] == 2)
            {
                if(OneSpeed)
                {
                    return;
                }
                if(command[6] != 0x1A || command[7] != 0)
                {
                    this.Log(LogLevel.Error, "Unsupported scanner speed");
                    return;
                }
                machine.ScheduleAction(TimeInterval.FromMilliseconds(20), _ => baud = 115200);
                return;
            }
            if(address == 0xD9)
            {
                machine.ScheduleAction(TimeInterval.FromMilliseconds(20), _ => State("factory"));
                return;
            }
            zone[address] = command[6];
            if(address == 2)
            {
                armed = (command[6] & 1) != 0;
                since = Now();
            }
        }

        private void Enqueue(byte[] bytes, int microseconds)
        {
            if(microseconds == 0)
            {
                microseconds = 10000000 / baud + 1;
            }
            var speed = baud;
            for(var i = 0; i < bytes.Length; i++)
            {
                var value = bytes[i];
                machine.ScheduleAction(TimeInterval.FromMicroseconds((ulong)((i + 1) * (long)microseconds)), _ =>
                {
                    if(baud == speed && SameBaud())
                    {
                        WriteChar(value);
                    }
                });
            }
        }

        private readonly IMachine machine;
        private readonly List<byte> buffer = new List<byte>();
        private readonly byte[] zone = new byte[256];
        private string[] shown;
        private string lastText;
        private double since, lastRead = double.NegativeInfinity;
        private int baud, period, showing;
        private bool armed;
    }
}
