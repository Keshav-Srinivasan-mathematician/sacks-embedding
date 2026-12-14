#!/usr/bin/env python3
"""Reproduce the source checks, Lean build, axiom audit and fresh kernel replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent


def hashes():
    files = []
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit("Checksum mismatch for " + name)
        files.append(path)
    print("Verified {} source and documentation checksums.".format(len(files)), flush=True)
    return files


def run(*args):
    print("\n$ " + " ".join(args), flush=True)
    begin = time.monotonic()
    result = subprocess.run(args, cwd=ROOT)
    elapsed = time.monotonic() - begin
    print("Exit {} after {:.1f} seconds.".format(result.returncode, elapsed), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)


def check_pins():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for dep in manifest["packages"]:
        folder = ROOT / manifest["packagesDir"] / dep["name"]
        command = ["git", "-C", str(folder)]
        got = subprocess.check_output(command + ["rev-parse", "HEAD"], text=True).strip()
        if got != dep["rev"]:
            raise SystemExit("Wrong dependency revision for " + dep["name"])
        if subprocess.run(command + ["diff", "--quiet", "HEAD", "--"]).returncode:
            raise SystemExit("Tracked dependency files changed in " + dep["name"])
        print("{}  {}".format(dep["name"], got), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="Fetch Mathlib's build cache for the imports of this project.")
    parser.add_argument("--hash-only", action="store_true",
                        help="Check files against SHA256SUMS without invoking Lean.")
    options = parser.parse_args()
    files = hashes()
    if options.hash_only:
        return
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    run("lake", "env", "lean", "--version")
    if options.cache:
        modules = set()
        for f in files:
            if f.suffix == ".lean":
                modules.update(re.findall(r"^import (Mathlib(?:\.[\w']+)+)\b",
                                          f.read_text(encoding="utf-8"), re.M))
        if not modules:
            raise SystemExit("No Mathlib imports found.")
        run("lake", "exe", "cache", "get", *sorted(modules))
    run("lake", "build")
    check_pins()
    run("lake", "env", "lean", "Audit.lean")
    run("lake", "env", "leanchecker", "--fresh", "-v", "Sacks")
    hashes()
    print("Verification passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except FileNotFoundError as exc:
        sys.exit(str(exc))
