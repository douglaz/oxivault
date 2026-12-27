using Antmicro.Renode.Core;
using Antmicro.Renode.Core.Structure;
using Antmicro.Renode.Peripherals.Bus;

namespace Antmicro.Renode.Peripherals.SD
{
    public class DiscoSd : STM32FSDMMC, IDoubleWordPeripheral
    {
        public DiscoSd(IMachine machine) : base(machine)
        {
            this.machine = machine;
            Detect.Set();
        }

        public GPIO Detect { get; } = new GPIO();
        public int BlockReads { get; private set; }
        public int WordsWritten { get; private set; }

        public void Insert(string image, long size)
        {
            Remove();
            var card = new SDCard(image, size, persistent: true);
            Register(card, NullRegistrationPoint.Instance);
            machine.SetLocalName(card, "card");
            cut = false;
            Detect.Unset();
        }

        public void Remove()
        {
            var card = RegisteredPeripheral;
            if(card != null)
            {
                Unregister(card);
                card.Dispose();
            }
            Detect.Set();
        }

        public void CutAfterWords(int count, bool reset)
        {
            wordsToCut = count;
            resetOnCut = reset;
        }

        public new uint ReadDoubleWord(long offset)
        {
            // SD physical-layer CMD8 returns R7 (VHS + check pattern). The bundled
            // card returns R1 in its native mode. Leave no-card timeouts intact.
            if(offset == 0x14 && lastCommand == 8 && RegisteredPeripheral != null && !cut)
            {
                return argument & 0xFFF;
            }
            var value = base.ReadDoubleWord(offset);
            // RXDAVL is distinct from the half-full flag and is used for the 8-byte SCR.
            if(offset == 0x34 && ReadDataBuffer.Count > 0)
            {
                value |= 1u << 21;
            }
            return value;
        }

        public new void WriteDoubleWord(long offset, uint value)
        {
            if(offset == 8)
            {
                argument = value;
            }
            if(offset == 0xC && (value & (1 << 10)) != 0)
            {
                lastCommand = value & 0x3F;
            }
            if(!cut || offset < 8 || offset == 0x38)
            {
                base.WriteDoubleWord(offset, value);
            }
        }

        public override void Reset()
        {
            base.Reset();
            Detect.Set(cut || RegisteredPeripheral == null);
        }

        protected override void ReadCard(SDCard card, uint size)
        {
            base.ReadCard(card, size);
            if(size >= 512)
            {
                BlockReads++;
            }
        }

        protected override void WriteCard(SDCard card, uint data)
        {
            if(!cut)
            {
                base.WriteCard(card, data);
                WordsWritten++;
            }
            if(wordsToCut > 0 && --wordsToCut == 0)
            {
                cut = true;
                Detect.Set();
                if(resetOnCut)
                {
                    machine.RequestReset();
                }
            }
        }

        private readonly IMachine machine;
        private uint argument, lastCommand;
        private int wordsToCut;
        private bool cut, resetOnCut;
    }
}
