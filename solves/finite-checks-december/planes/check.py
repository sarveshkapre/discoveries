"""Rebuild the order-seven finite checks in a temporary directory."""
from hashlib import file_digest
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
import filecmp
import os
import runpy
import subprocess

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "sources/small-orders/order-seven"


def main():
    compiler = which("clang++") or which("c++")
    if compiler is None:
        raise SystemExit("A C++20 compiler is required.")
    with TemporaryDirectory() as scratch:
        out = Path(scratch)
        env = dict(PATH=os.defpath, HOME=scratch, TMPDIR=scratch, LC_ALL="C")
        def run(*args):
            subprocess.run(args, cwd=out, env=env, check=True)
        for name in ("frames", "prove", "controls"):
            flags = ["-O2", "-fsanitize=undefined"] if name == "controls" else ["-O3"]
            run(compiler, "-std=c++20", *flags, SOURCE / (name + ".cpp"), "-o", out / name)
        for algorithm in ("rows", "cliques"):
            run(out / "frames", algorithm, "7", "68", out / (algorithm + ".tsv"))
        rows = out / "rows.tsv"
        assert filecmp.cmp(rows, out / "cliques.tsv", shallow=False)
        with rows.open("rb") as table:
            signature = file_digest(table,"sha256").hexdigest()
        assert signature == "70986cc9f3814a81001bc425c4e91a8b95a271c384a20d9c2c6740492f572afe"
        print("Both generated tables agree:", signature, flush=True)
        run(out / "prove", rows)
        run(out / "controls")
    check = runpy.run_path(str(ROOT / "sources/check_construction.py"))["check"]
    print("Attaining construction:", check(7))


if __name__ == "__main__":
    main()
