#!/usr/bin/env python3
"""signer_faults.py FOLDER TOOLS [NAME...]: the journeys of the signer on trial. Each fault goes into a copy of the
sources, and the journey named with it must fail with these words. JOBS says how many run side by side."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[1:1] = [str(HERE.parent / "disco")]
from planted import copied, named, planted, verdict  # noqa: E402

PARTS = ("buttons", "card", "core", "cube", "curve", "files", "maix", "q", "screen", "scripts", "sight", "simulator",
         "specter")
# Name, journey, what it says, and the file, what is there and what the fault makes of it, once or more.
# The pages are the same in the simulator, where this is much faster.
SIMULATOR = [
    ("enter-again-signs", "buttons", "[Sign the payment]", "buttons/src/lib.rs",
     "            return Ok(match self.pick(&page, 1, false)? {\n                0 if self.sure(question, text, b\"Not yet\", now)? =>",
     "            return Ok(match self.pick(&page, 0, false)? {\n                0 if question != text.as_bytes() || now.is_empty() =>"),
    ("no-second-question", "buttons", "['previous'], then Enter: Signed", "buttons/src/lib.rs",
     "0 if self.sure(question, text, b\"Not yet\", now)? =>", "0 if question != text.as_bytes() || now.is_empty() =>"),
    ("second-question-marked", "buttons", "['previous', 'enter']", "buttons/src/lib.rs",
     "self.pick(&page, 0, false)? == 1", "self.pick(&page, 1, false)? == 1"),
    ("address-one-letter-off", "accounts", "The code has", "buttons/src/lib.rs",
     "let (title, rows) = (page.title(), page.rows());",
     "let (title, mut rows) = (page.title(), page.rows());\n        rows[3] = Line::of(&[b\"khqa t49s 06pv dx\"]).unwrap_or_default();"),
    ("page-stays-below", "typing", "Not all is text", "buttons/src/page.rs",
     "        frame.fill(0, TOP, SIDE, SIDE - TOP, Color::Black);\n", ""),
    ("part-counted-twice", "codes", "Twice the same part", "screen/src/app.rs",
     "        let mut unreadable = false;\n", "        let (mut unreadable, mut codes) = (false, 0);\n", "screen/src/app.rs",
     "here: total - self.joiner.missing(),", "here: codes,", "screen/src/app.rs",
     "            if !unreadable {\n", "            if !unreadable {\n                codes += 1;\n"),
    ("series-stands-still", "codes", "do not change by themselves", "buttons/src/lib.rs",
     "Event::Tick if moves =>", "Event::Tick if !moves =>"),
    ("drawing-always-right", "new-words", "wrong-drawing has changed", "screen/src/backup.rs",
     "Ok(gives::<F>(code, words))", "Ok(gives::<F>(code, words) || true)"),
    ("part-upside-down", "new-words", "no code", "screen/src/codes.rs",
     "self.code.dark(left + x, top + y)", "self.code.dark(left + x, top + height - 1 - y)"),
    ("backup-always-right", "words-codes", "This is not 'Not the same wallet'", "screen/src/backup.rs",
     "let same = master.same(&backup.0);", "let same = master.same(&backup.0) || true;"),
    ("half-hour", "accounts", "locked has changed", "buttons/src/lib.rs", "self.ticks >= LONGEST {",
     "self.ticks >= 6 * LONGEST {"),
]
BOARD = [
    ("code-stays-in-painter", "leave-part-quiet", "part, after quiet: {'sram'", "screen/src/backup.rs",
     "                    self.painter.wipe();\n", "", "screen/src/app.rs", "        self.painter.wipe();\n", ""),
    ("frame-not-wiped", "leave-part-quiet", "the picture", "buttons/src/lib.rs",
     "        *self.frame = Frame::new();\n        self.device.show(self.frame);", "        self.device.show(&Frame::new());"),
    ("secret-left-behind", "leave-wallet-forget", "wallet, after forget: ", "screen/src/app.rs",
     "        app.wipe_wallet();\n        wipe_stack(stack);\n", "        app.wipe_wallet();\n", "screen/src/app.rs",
     "        match &wallet {\n            Some(master) => self.home(&master.0, wallet_file),\n            None => Ok(Next::Start),\n        }\n",
     "        let end = match &wallet {\n            Some(master) => self.home(&master.0, wallet_file),\n            None => Ok(Next::Start),\n"
     "        };\n        core::mem::forget(wallet);\n        end\n"),
    ("start-keeps-memory", "leave-typed-reset", "reset leaves the memory", "cube/src/start.s",
     "li t1, 0x80600000", "li t1, 0x80200000"),
    ("end-keeps-memory", "leave-wallet-silent", "silent leaves the memory", "cube/src/end.s",
     "li t1, 0x80600000", "li t1, 0x80200000"),
    ("crash-keeps-memory", "leave-typed-crash", "crash: the restart found", "maix/src/main.rs",
     "    board::wipe_after_crash();\n", ""),
    ("crash-stays-in-cache", "leave-typed-crash", "crash: the restart found", "cube/src/end.s",
     "    bltu t0, t1, .Lbehind\n", ""),
    ("start-stays-in-cache", "leave-typed-reset", "reset leaves the memory at 0x40", "maix/src/main.rs",
     "    board::write_back_all();\n", ""),
    ("page-stays-in-cache", "leave-wallet-forget", "The search does not find the keys", "maix/src/device.rs",
     "        board::write_back_used(crate::STACK);\n", ""),
    ("stack-stays-in-cache", "leave-wallet-forget", "", "cube/src/signer.rs",
     "wrapping_byte_sub(stack * 1024)", "wrapping_byte_sub(stack)"),
    ("second-core-awake", "leave-typed-reset", "The second core is awake", "cube/src/start.s",
     "    bnez t0, .Lpark\n", "    bnez t0, .Lbusy\n", "cube/src/start.s",
     ".balign 4\ntrap:", ".Lbusy:\n    addi t1, t1, 1\n    j .Lbusy\n.balign 4\ntrap:"),
    ("watchdog-never-bites", "leave-typed-hang", "", "cube/src/lib.rs", "write(WDT, 0, 1);", "write(WDT, 0, 0);"),
    ("watchdog-not-fed", "times-time-64-2-0", "", "maix/src/main.rs",
     "Telling(|| food.earned(OPERATION))", "Telling(|| food.earned(0 * OPERATION + u32::MAX))"),
    ("power-stays-on", "leave-wallet-off", "Not off: ", "cube/src/signer.rs", "0x200 | 0x80 |", "0x200 |"),
    ("card-error-hidden", "pulled", "(1, 1, 0): ", "maix/src/device.rs",
     "        oxivault_signer_card::save(&mut card, &volume, name, bytes)",
     "        let _ = oxivault_signer_card::save(&mut card, &volume, name, bytes);\n        Ok(())"),
    # With less food than usual, or this would take hours.
    ("card-work-for-ever", "times-tap-1", "Started again", "maix/src/device.rs",
     "        oxivault_signer_card::list(&mut card, &volume, files)",
     "        while Volume::open(&mut card).is_ok() {}\n        oxivault_signer_card::list(&mut card, &volume, files)",
     "specter/src/food.rs", "const PORTIONS: u32 = 400_000;", "const PORTIONS: u32 = 5_000;"),
    ("enter-repeats", "presses", "This is not 'Address type'", "maix/src/device.rs",
     "held & (NEXT | PREVIOUS) != 0", "held != 0"),
    ("repeat-keeps-wallet-open", "leave-wallet-quiet", "Five quiet minutes", "maix/src/device.rs",
     "            Some(Event::Repeat(press))", "            self.idle = now;\n            Some(Event::Key(press))"),
    ("press-during-work", "presses", "A press during the work counts", "maix/src/device.rs",
     "            fingers.buttons.ignore_held();\n            fingers.again = now.wrapping_add(HELD);\n", ""),
    ("camera-stays-on", "leave-scan-reset", "the camera is on", "cube/src/camera.rs",
     "        camera_off();\n        for at", "        for at"),
    ("picture-not-wiped", "leave-scan-reset", "a picture stays in the memory", "cube/src/camera.rs",
     "unsafe { past(at).write_volatile(0) }", "let _ = at;"),
    ("reader-not-wiped", "leave-scan-reset", "a picture stays in the memory", "maix/src/device.rs",
     "            view(&mut self.display, |_, _| 0);\n        }\n        self.sight.wipe();",
     "            view(&mut self.display, |_, _| 0);\n        }"),
    ("camera-waited-for-ever", "leave-scan-reset", "This is not 'The camera does not answer'", "cube/src/camera.rs",
     "while deadline.pending() {\n                if read(DVP", "while deadline.pending() || true {\n                if read(DVP"),
    ("live-picture-mirrored", "hands-on", "scan.png", "maix/src/device.rs",
     "(side - 1 - y) * EVERY", "y * EVERY"),
    ("scanned-code-keeps-wallet-open", "leave-scan-quiet", "Five quiet minutes", "buttons/src/lib.rs",
     "            Event::Key(_) => self.ticks = 0,", "            Event::Key(_) | Event::Scanned => self.ticks = 0,"),
    ("row-of-dots-missing", "new-words", "", "maix/src/device.rs", "if from < to {", "if from < to && y != 100 {"),
]


def run(command, name, **options):
    done = subprocess.run(command, capture_output=True, text=True, **options)
    if done.returncode:
        sys.exit(f"{name}: {done.stdout[-500:]}{done.stderr[-2000:]}")


def build(folder, copy, fault):
    """The simulator or the image with this fault. All of them share what does not change."""
    name, _, _, *edits = fault
    (folder / name).mkdir()
    with planted(copy, name, edits):
        # Cargo does not know that the program depends on these.
        for file in ("maix/src/main.rs", "cube/src/lib.rs"):
            os.utime(copy / file)
        if fault in SIMULATOR:
            target = folder / "simulator"
            run(["cargo", "build", "--release", "--locked", "--bins", "--target-dir", target], name, cwd=copy / "simulator")
            where = folder / name / "simulator"
            (target / "release/oxivault-signer-simulator").rename(where)
        else:
            run(["sh", copy / "scripts/cube-image.sh", folder / name, "signer"], name,
                env=dict(os.environ, CUBE_TARGET=str(folder / "target")))
            where = folder / name / "signer.bin"
    for file in edits[::3]:
        os.utime(copy / file)
    return where


def check(folder, tools, fault, where):
    name, journey, says, *_ = fault
    done = subprocess.run([sys.executable, HERE / "signing.py", where, tools, folder / name, journey],
                          capture_output=True, text=True)
    return verdict(name, journey, says, done)


def main():
    folder, tools = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    chosen = named(SIMULATOR + BOARD, sys.argv[3:])
    copy = copied(folder / "signer", PARTS)
    with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        results = [pool.submit(check, folder, tools, fault, build(folder, copy, fault)) for fault in chosen]
        caught = sum(result.result() for result in results)
    print(f"{caught} of {len(chosen)} faults caught")
    sys.exit(caught != len(chosen))


main()
