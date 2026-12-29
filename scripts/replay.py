"""Replay each proof module in its own leanchecker process."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys


def replay(name):
    run = subprocess.run(
        [sys.argv[1], "--verbose", name],
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(run.stdout.rstrip(), flush=True)
    run.check_returncode()
    return name


if __name__ == "__main__":
    modules = ["A7." + p.stem for p in Path("A7").glob("*.lean")] + ["Solution"]
    modules.sort()
    with ThreadPoolExecutor(max_workers=int(os.environ.get("REPLAY_JOBS", "3"))) as pool:
        checked = list(pool.map(replay, modules))
    if checked != modules:
        raise SystemExit("Module list mismatch")
    print(f"leanchecker PASS {len(checked)}/{len(modules)} modules")
