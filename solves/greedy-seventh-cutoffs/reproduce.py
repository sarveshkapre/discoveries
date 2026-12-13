"""Rebuild every search and check both inequalities using exact arithmetic.

Requires Python 3.10+ and a C++20 compiler with signed 128-bit integers.
Run in a writable checkout. The program creates a new subdirectory.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    output = Path(tempfile.mkdtemp(dir=here, prefix="recomputed-")).resolve()
    print("Output directory", output.name, flush=True)
    py = [sys.executable, "-I", "-B"]
    cc = [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
          "-Werror", "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all"]
    def run(command, dest=None, source=None):
        print("Running", Path(command[0]).name if command[0] != py[0] else command[3], flush=True)
        with open(output / dest if dest else os.devnull, "wb") as out, \
                open(output / source if source else os.devnull, "rb") as inp:
            subprocess.run(command, cwd=here, stdin=inp, stdout=out if dest else None, check=True)

    for name in ("box_search", "finite_cover", "affine_cover"):
        run([*cc, name + ".cpp", "-o", output / name])
    inputs = [str(i) for i in range(1, 1200)]
    run([output / "box_search", "predicted_digits.tsv", *inputs], "scan.tsv")
    run([*py, "verify_seventh.py", output / "scan.tsv"])
    run([*py, "seventh.py", *inputs], "terms.tsv")
    run([output / "finite_cover"], "finite.tsv", "terms.tsv")
    run([*py, "check_finite.py", output / "finite.tsv"])
    run([output / "affine_cover", "predicted_digits.tsv", "fitted_digits.tsv",
         "0", "299", output / "affine.tsv"], "affine.log")
    run([*py, "check_affine_cover.py", output / "affine.tsv", "0", "299",
         "--cutoff", "4", "--tightening-cutoff", "200"])
    print("Both sides verified for h = 1..1199 and every h = 300n + r with n >= 4.")


if __name__ == "__main__":
    main()
