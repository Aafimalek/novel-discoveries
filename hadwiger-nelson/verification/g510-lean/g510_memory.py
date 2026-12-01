#!/usr/bin/env python3
"""Wait for the Windows host memory budget before launching a Lean module."""

import os
import shutil
import subprocess
import time


def wait_memory():
    powershell = "powershell" if os.name == "nt" else "powershell.exe"
    if shutil.which(powershell) is None:
        raise SystemExit(f"Cannot verify the Windows host memory budget: {powershell} is unavailable")
    command = [powershell, "-NoProfile", "-NonInteractive", "-Command",
               "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory"]
    while True:
        try:
            result = subprocess.run(command, capture_output=True, text=True, timeout=20, check=True)
            free = int(result.stdout.strip())
        except (ValueError, subprocess.SubprocessError):
            free = None
        if free is not None and free >= 2_500_000:
            print(f"Windows FreePhysicalMemory {free} KB", flush=True)
            return
        status = "unavailable" if free is None else f"{free} KB"
        print(f"Windows FreePhysicalMemory {status}. Waiting 60 seconds.", flush=True)
        time.sleep(60)


if __name__ == "__main__":
    wait_memory()
