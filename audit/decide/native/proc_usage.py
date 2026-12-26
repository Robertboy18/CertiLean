"""Linux process group accounting for scheduler-managed benchmark jobs."""

import os
from pathlib import Path

TICKS = os.sysconf("SC_CLK_TCK")
PAGE = os.sysconf("SC_PAGE_SIZE")


def cpu_model():
    with open("/proc/cpuinfo") as info:
        return next((line.split(":", 1)[1].strip() for line in info
                     if line.startswith("model name")), None)


def sample(pgid):
    """CPU seconds including reaped children, and current aggregate RSS in MiB."""
    ticks = pages = 0
    found = False
    for entry in os.scandir("/proc"):
        if not entry.name.isdecimal():
            continue
        try:
            # The comm field (2) can itself contain spaces and parentheses.
            fields = (Path(entry.path) / "stat").read_bytes().rsplit(b") ", 1)[1].split()
        except (OSError, IndexError):
            continue
        if int(fields[2]) == pgid:
            found = True
            ticks += sum(map(int, fields[11:15]))
            pages += int(fields[21])
    return (ticks / TICKS if found else None), pages * PAGE // (1024 * 1024)
