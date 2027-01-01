"""Renode, which gets one command after the other while a journey looks at what comes."""
import os
import re
import subprocess

from journey import require

DONE = "@@@ DONE"


class Monitor:
    """For a board with a `directory`, and with the `commands` that prepare it."""
    process, log, log_file = None, "", None
    # What the models may complain about, and what every log of the board has.
    allowed, sign = [], ""

    def start_renode(self):
        temp = self.directory / "tmp"
        temp.mkdir(exist_ok=True)
        # On the console the log would come in the middle of the answers.
        self.process = subprocess.Popen(
            ["renode", "--disable-gui", "--console", "--plain", "--hide-log", "-P", "-1",
             "--config", self.directory / "renode.config"],
            cwd=temp, env=dict(os.environ, TMPDIR=str(temp), XDG_CONFIG_HOME=str(temp), DOTNET_EnableDiagnostics="0"),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        # The monitor repeats what it is told. A variable keeps the mark out of that.
        self.process.stdin.write(f'$done="{DONE}"\n'.encode())
        self.process.stdin.flush()
        line = b""
        while DONE not in line.decode(errors="replace"):
            line = self.process.stdout.readline()
            require(line, "Renode ended at its start")
        self.command(f"logFile @{self.directory / 'renode.log'} true")
        self.log_file = (self.directory / "renode.log").open(errors="replace")
        for line in self.commands:
            self.command(line)

    def command(self, line):
        """The answer of the monitor."""
        if self.process is None:
            self.commands.append(line)
            return None
        self.process.stdin.write(f"{line}\necho $done\n".encode())
        self.process.stdin.flush()
        answer = ""
        while DONE not in answer:
            got = self.process.stdout.readline().decode(errors="replace")
            require(got, f"Renode ended at {line}")
            answer += got
        for bad in ("There was an error executing command", "No such command", "Could not"):
            require(bad not in answer, f"{line}: {answer[-600:]}")
        self.read_log()
        return re.sub(r"\((monitor|disco|cube)\)", "", answer)

    def read_log(self):
        """The log comes a little later than what it tells about."""
        if self.log_file is None:
            return
        new = self.log_file.read()
        self.log += new
        errors = [row for row in new.splitlines() if "[ERROR]" in row]
        require(all(any(text in row for text in self.allowed) for row in errors), f"{errors[:5]}")

    def close(self, check=True):
        """The end, with a last look at the log."""
        if self.process:
            process, self.process = self.process, None
            if check:
                process.stdin.write(b"quit\n")
                process.stdin.close()
            else:
                process.kill()
            process.stdout.read()
            process.wait()
            if check:
                self.read_log()
                require(self.sign in self.log, "This is not the log of the board")

    def value(self, line):
        """The number that the monitor gives."""
        return int(re.findall(r"^\s*(0x[0-9a-fA-F]+|\d+)\s*$", self.command(line), re.M)[-1], 0)
