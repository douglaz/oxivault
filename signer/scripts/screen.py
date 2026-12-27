"""A display that nobody sees, for programs with a window. The desktop's own display is never used."""

import os, pathlib, subprocess, tempfile, time

SOCKETS = pathlib.Path("/tmp/.X11-unix")


class Display:
    def __init__(self, width, height):
        # An X server in a network of its own takes a number that is in use outside, and removes the
        # socket of the other server. So it gets a folder of its own for the sockets: see window.sh.
        assert SOCKETS.is_mount() and not any(SOCKETS.iterdir()), "start this with window.sh"
        read, write = os.pipe()
        self.messages = tempfile.TemporaryFile()
        self.server = subprocess.Popen(
            ["Xvfb", "-displayfd", str(write), "-screen", "0", f"{width}x{height}x24", "-dpi",
             "96", "-nolisten", "tcp", "-noreset"], pass_fds=[write], stderr=self.messages)
        os.close(write)
        self.manager, self.size = None, (width, height)
        # Up to the end of the line: the server ends if nobody reads all that it writes.
        with os.fdopen(read) as number:
            self.name = ":" + number.readline().strip()
        # Whatever would lead to another display or to the desktop's session goes away.
        hidden = ("DISPLAY", "WAYLAND_DISPLAY", "XAUTHORITY", "DBUS_SESSION_BUS_ADDRESS",
                  "XDG_RUNTIME_DIR")
        self.env = {k: v for k, v in os.environ.items() if k not in hidden} | {"DISPLAY": self.name}

    def manage(self, home):
        """Lets a window manager run, which reads and writes nothing outside this folder. Programs with
        several windows need one, to have the keyboard in the right window. It draws no title bars:
        some programs do not know where they are with one."""
        settings = home / ".config/openbox"
        settings.mkdir(parents=True)
        (settings / "rc.xml").write_text(
            '<openbox_config xmlns="http://openbox.org/3.4/rc"><applications><application class="*">'
            "<decor>no</decor></application></applications></openbox_config>")
        env = self.env | {"HOME": str(home), "XDG_CONFIG_HOME": f"{home}/.config",
                          "XDG_CACHE_HOME": f"{home}/.cache", "XDG_DATA_HOME": f"{home}/.local/share"}
        self.manager = subprocess.Popen(["openbox"], env=env,
                                        stderr=subprocess.DEVNULL)

    def run(self, *command):
        done = subprocess.run(command, env=self.env, capture_output=True)
        assert done.returncode == 0, (command, done.stderr)
        return done.stdout

    def tool(self, *command):
        return self.run("xdotool", *map(str, command)).decode().strip()

    def windows(self, title):
        return subprocess.run(["xdotool", "search", "--onlyvisible", "--name", title], env=self.env,
                              capture_output=True, text=True).stdout.split()

    def find(self, title, seconds=60):
        """The window with this title, when it is there."""
        end = time.time() + seconds
        while time.time() < end:
            if found := self.windows(title):
                return found[-1]
            time.sleep(0.2)
        self.messages.seek(0)
        print(f"no window {title}; the X server: {self.server.poll()}",
              self.messages.read().decode(errors="replace"))
        self.picture("missing.png")
        raise SystemExit(1)

    def picture(self, file, window="root", *options):
        self.run("import", "-window", window, *options, str(file))

    def close(self):
        if self.manager:
            self.manager.terminate()
            self.manager.wait()
        self.server.terminate()
        self.server.wait()
