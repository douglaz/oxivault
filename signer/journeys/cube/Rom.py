"""K210 mask ROM serial diagnostics used by Kboot."""

import re

from Antmicro.Renode.Peripherals.CPU import RegisterValue
from System import Array, Byte
from System.IO import File


def mc_cube_rom_console():
    bus = monitor.Machine.SystemBus
    uart = 0x38000000
    bus.WriteDoubleWord(uart + 8, 1)

    def string(address, limit):
        chars = []
        for index in range(limit):
            byte = bus.ReadByte(address + index)
            if byte == 0:
                return "".join(chars)
            chars.append(chr(byte))
        raise ValueError("Unterminated ROM console string")

    def print_message(cpu, _):
        pointer = cpu.GetRegister(10).RawValue
        if pointer:
            template = string(pointer, 256)
            arguments = []
            for field in re.findall(r"%(?:0?\d*)?[suX]", template):
                if len(arguments) == 7:
                    raise ValueError("ROM console arguments exceed register arguments")
                value = cpu.GetRegister(11 + len(arguments)).RawValue
                arguments.append(string(value, 256) if field.endswith("s") else value & 0xffffffff)
            output = template % tuple(arguments)
            for char in output:
                bus.WriteDoubleWord(uart, ord(char))
        else:
            output = ""
        cpu.SetRegisterUlong(10, len(output))
        cpu.PC = cpu.GetRegister(1)

    for cpu in bus.GetCPUs():
        for address in (0x88001418, 0x880016b0):
            bus.WriteDoubleWord(address, 0x00008067)  # ret
            cpu.AddHook(address, print_message)


def mc_cube_save_picture(path):
    panel = monitor.Machine["sysbus.spi0"].Target
    print(panel.Status())
    panel.SavePicture(path)


def mc_cube_half_command():
    monitor.Machine["sysbus.spi0"].Target.ReceiveHalfCommand()


def mc_cube_insert_card(path, size):
    monitor.Machine["sysbus.spi1"].Target.Insert(path, size)


def mc_cube_remove_card():
    monitor.Machine["sysbus.spi1"].Target.Remove()


def mc_cube_stall_card():
    monitor.Machine["sysbus.spi1"].Target.Stall()


def mc_cube_corrupt_card_read():
    monitor.Machine["sysbus.spi1"].Target.CorruptNextRead()


def mc_cube_check_card_writes():
    monitor.Machine["sysbus.spi1"].Target.CheckWriteCrc = True


def mc_cube_interrupt_write(block, byte, prefix, power):
    monitor.Machine["sysbus.spi1"].Target.InterruptWrite(block, byte, prefix, power)


deepest = 0


def mc_cube_measure_stack(address):
    """The signer calls `wipe_stack` after every work. This does it instead, and first looks how deep the work went."""
    bus = monitor.Machine.SystemBus
    top, size, whole = 0x80600000, 0x20000, 64

    def wipe(cpu, _):
        global deepest
        if cpu.GetRegister(10).RawValue != whole:
            return
        pointer = cpu.GetRegister(2).RawValue
        below = bus.ReadBytes(top - size, int(pointer - (top - size)))
        used = next((i for i, byte in enumerate(below) if byte), len(below))
        deepest = max(deepest, size - used)
        bus.WriteBytes(Array.CreateInstance(Byte, len(below)), top - size)
        cpu.PC = cpu.GetRegister(1)

    monitor.Machine["sysbus.hart0"].AddHook(address, wipe)


def mc_cube_stack():
    print(deepest)


def mc_cube_write_back():
    """The cache of apart.repl may do this at any time, once or not at all."""
    bus = monitor.Machine.SystemBus
    bus.WriteBytes(bus.ReadBytes(0x80000000, 0x600000), 0x40000000)


marked = 0


def mc_cube_mark_at_reset():
    """What was at the mark of ../chip.py before the start of the program."""
    print(marked)


def mc_cube_trial_reset(path):
    payload = File.ReadAllBytes(path)
    bus = monitor.Machine.SystemBus
    hart0 = monitor.Machine["sysbus.hart0"]
    hart1 = monitor.Machine["sysbus.hart1"]
    bus.WriteDoubleWord(0x1000, 0x0000006f)  # j .
    bus.WriteDoubleWord(0x1004, 0x10500073)  # wfi
    bus.WriteDoubleWord(0x1008, 0xffdff06f)  # j -4

    def boot(cpu, _):
        global marked
        marked = bus.ReadDoubleWord(0x80300000) | bus.ReadDoubleWord(0x40300000)
        bus.WriteBytes(payload, 0x80000000)
        cpu.PC = RegisterValue.Create(0x80000000, 64)

    def sleep(cpu, _):
        cpu.PC = RegisterValue.Create(0x1004, 64)

    hart0.AddHook(0x1000, boot)
    hart1.AddHook(0x1000, sleep)
