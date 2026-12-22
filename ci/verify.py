"""Run from any directory using Python 3.10+ and elan."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*args):
    print("+", *args[:5], "..." if len(args) > 5 else "", flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def modules():
    files = {"Verify": ROOT / "Verify.lean", "TetrationEnergy": ROOT / "TetrationEnergy.lean"}
    for path in (ROOT / "TetrationEnergy").rglob("*.lean"):
        files[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path
    seen, mathlib = set(), set()
    pending = ["Verify"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = files[name].read_text(encoding="utf-8-sig")
        for dep in re.findall(r"(?m)^[ \t]*(?:public )?import\s+([\w.]+)", source):
            if dep.split(".")[0] == "TetrationEnergy":
                pending.append(dep)
            elif dep.split(".")[0] == "Mathlib":
                mathlib.add(dep)
    if files.keys() - seen:
        raise SystemExit(f"Outside Verify import graph: {sorted(files.keys() - seen)}")
    print(f"{len(seen)-1} local modules reachable from Verify", flush=True)
    return sorted(mathlib)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch imported Mathlib modules first")
    parser.add_argument("--fresh", action="store_true", help="also replay with leanchecker")
    options = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    imports = modules()
    run(sys.executable, "-B", "checks/cubic.py")
    if options.cache and imports:
        run("lake", "exe", "cache", "get", *imports)
    run("lake", "build")
    run("lake", "env", "lean", "Verify.lean")
    if options.fresh:
        run("lake", "env", "leanchecker", "--fresh", "Verify")
