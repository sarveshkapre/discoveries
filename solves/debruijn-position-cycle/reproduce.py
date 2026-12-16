"""Rebuild a packed witness in this directory. Existing outputs are never overwritten.

Requires Python 3.11 or newer and the local C++ programs compiled in this directory.
"""
from pathlib import Path
import hashlib
import argparse
import subprocess

# Order maps to the zero-based tree index and the SHA-256 digests of the
# position/vertex exception list and of the full, big-endian packed word.
PROOFS = {
    25: (2, "efad384a87000b866f542372db2de6f36ed9feea8a101537de5cc4f518028ab5",
         "1050014aac6922e4d26f25f278e6b671526110538851a7234fe2e9c27b8c7be7"),
    26: (0, "7e447bb5dc08f4d6a52a7ba48194ee517157c13fee41b86141fc2860a8304890",
         "a897b9e3d8a89f8d2a29cf2e9ec257cc9f45465281861f4dc0b5b1d4b630b3c7"),
    27: (1, "39d6612812f53855a81ea5812f4753bb8014ecb26dcac5bcefb04c204ea06baa",
         "2f7e61924385d16cd3306007edd86c8c279baf8779b01c23e23340a1507f3807"),
    28: (0, "ce4a1fbb658744ee31497399114b2678609921bb24092477c822a9ab06df9950",
         "fe5f9e7fa23cc71af3bc7db7a77fe32bc34bdb23c1eeea8f7610fc6384453287"),
    29: (1, "4f45e78c8f701af567afb9003c586fed192fabef3e1b536eff9bdf731d13546c",
         "0aefdc13afcf0f89fb8f5637df218e72266cc84e2883dfa0b5b00b1436d3189b"),
    30: (0, "3ce7bb80636e5fddac173630b8ae32aa1bf202eafc1735f5bf7daa383cc06973",
         "2ea80cef0a9b3760fe216392517b079feffc983eed9512074cde5498446a7d22"),
    31: (0, "c334823951df0bedb40a1c55027a543ee46e482177c4c87326f864dd9e32bb80",
         "f05a5cafeb6dcb76a41c15a9be5aa7f3019331470e9e0791b5d2299f2400b8dd"),
    32: (0, "40ea2386621034ccc76a102c3ae7bb8d0c06769cf97a81dadd9e36a59e91af77",
         "5deb2eef3ef9729f836fe42aa76df7d2e13d5847bc1362644931ec110687b335"),
}


def digest(p):
    if p.is_symlink() or not p.is_file():
        raise ValueError("expected a regular input file")
    with p.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def check(n, workers, also_bitmap, also_serial, reuse):
    tree, expected, full = PROOFS[n]
    moves = Path(f"moves{n}.txt")
    packed = Path(f"w{n}.bits")
    if digest(moves) != expected:
        raise ValueError("changed exception list")
    if not reuse:
        subprocess.run(["./compact", "decode", str(n), "20261128", moves, packed, str(tree)], check=True)
    if digest(packed) != full:
        raise ValueError("packed word differs from the certified witness")
    print(f"Order {n} SHA-256 {full}", flush=True)
    subprocess.run(["./orbit", str(n), packed, str(workers)], check=True)
    if also_bitmap:
        subprocess.run(["./segmented", str(n), packed, str(workers)], check=True)
    if also_serial:
        subprocess.run(["./serial", str(n), packed], check=True)


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("orders", type=int, nargs="+", choices=range(25, 33))
    args.add_argument("--workers", type=int, default=1, choices=range(1, 65))
    args.add_argument("--bitmap", action="store_true", help="also test every window for uniqueness")
    args.add_argument("--serial", action="store_true", help="also run the serial rolling-window check")
    args.add_argument("--reuse", action="store_true", help="verify an already decoded file after comparing its digest")
    a = args.parse_args()
    for order in a.orders:
        check(order, a.workers, a.bitmap, a.serial, a.reuse)
