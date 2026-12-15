"""Negative controls and small end-to-end comparisons. Run after building all four programs."""
from pathlib import Path
import subprocess
import tempfile
import shutil
import sys


def run(here, cmd, success):
    p = subprocess.run(cmd, cwd=here, capture_output=True, text=True, timeout=120)
    if (p.returncode == 0) != success or p.returncode < 0:
        raise RuntimeError((cmd, p.returncode, p.stdout, p.stderr))
    return p


def small(here):
    run(here, ["./orbit", "--test"], True)
    bad = Path(here) / "bad.bits"
    for k in (0, 1, 2):
        bad.write_bytes(bytes(k))
        for cmd in (["./orbit", "3", bad.name, "2"], ["./segmented", "3", bad.name, "1"],
                    ["./serial", "3", bad.name]):
            run(here, cmd, False)
    # All 256 words of order three against the direct definition.
    total = 0
    for byte in range(256):
        bad.write_bytes(bytes([byte]))
        s = f"{byte:08b}" * 2
        p = [int(s[i:i+3], 2) for i in range(8)]
        y = 0
        for i in range(1, 9):
            y = p[y]
            if y == 0:
                break
        accept = i == 8 and y == 0
        total += int(accept)
        run(here, ["./orbit", "3", bad.name, "1"], accept)
    if total != 2:
        raise AssertionError("expected exactly two single cycles")


def main():
    with tempfile.TemporaryDirectory() as name:
        here = Path(name)
        for f in ["compact", "orbit", "segmented", "serial", "reproduce.py", "moves25.txt"]:
            shutil.copy(f, here / f)
        small(here)
        print("The order-three files agree with a direct orbit. All three checkers reject malformed or constant inputs.")
        cmd = [sys.executable, "-IB", "reproduce.py", "25", "--bitmap", "--serial"]
        ok = run(here, cmd, True)
        print(ok.stdout.strip())
        run(here, cmd, False)
        run(here, cmd + ["--reuse"], True)
        recovered = here / "roundtrip.txt"
        run(here, ["./compact", "extract", "25", "20261128", "w25.bits", recovered.name, "2"], True)
        moves = here / "moves25.txt"
        if recovered.read_bytes() != moves.read_bytes():
            raise ValueError("noncanonical exception list")
        moves.write_bytes(b"0 0\n")
        changed = run(here, cmd + ["--reuse"], False)
        if "changed exception list" not in changed.stderr:
            raise ValueError("wrong failure")
        run(here, ["./compact", "decode", "25", "20261128", moves.name, "invalid.bits", "2"], False)
        print("Order 25 round trip, output collision, digest failure and wrong first departure passed.")


if __name__ == "__main__":
    main()
