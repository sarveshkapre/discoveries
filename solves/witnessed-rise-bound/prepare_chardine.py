"""Stage only the six checked modules from a separate local recaman-growth checkout.

No downloads, shell commands, package-manager calls or writes to the checkout.
The source is Clément Chardine's formalization, under the Apache License 2.0.
Expected commit a4ead171af5be0f5cc199d4d7eadb16b3afcb75f.
"""
from hashlib import sha256
from pathlib import Path
import sys

DIGESTS = {
    "Sequence": "a049789d38e06ab9f26eb54f45afb8b4e3154a24d7d13b82fa952acd3fb834be",
    "Game": "40dd4a508dc06516f821acf335e37e98d05b43a370d8f19658f7e74589d9990a",
    "Window": "41d88c88ea687ae975ceaadcefba2cfecdbabb9b25d7347851fd838d8cba0eec",
    "Growth": "17291577676dbeccb0d799f5a4059c7bf91e4fff45600df5f14c173a82fa949a",
    "Balance": "2a19cb792362a55ee3a1de9127a90782ff99f5079e208039f5a45117665419aa",
    "Dial": "b381dd89f59c7036e4d26fc937c2be6934e2c2acd5eb23674c9a377e79801bb9"
}

def prepare(source, out):
    files = {}
    for name, digest in DIGESTS.items():
        f = source / "lean" / "Recaman" / (name + ".lean")
        if f.is_symlink() or not f.is_file() or f.stat().st_size > 40000:
            raise ValueError("missing or unexpected source file for " + name)
        data = f.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("different source revision for " + name)
        files[name] = data.replace(b"ite_eq_right", b"if_neg").replace(b"ite_eq_left", b"if_pos")
    out.mkdir()
    for name, data in files.items():
        with (out / (name + ".lean")).open("xb") as f:
            f.write(data)
    print("Verified six source files. Compatibility edits affect two names in Balance and Dial.")

if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -I prepare_chardine.py PATH_TO_RECAMAN_GROWTH")
    prepare(Path(sys.argv[1]), Path("Recaman"))
