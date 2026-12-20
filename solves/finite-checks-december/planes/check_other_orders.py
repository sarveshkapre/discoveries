"""Reproduce the order-eight upper bound or the one- and two-error source tables."""
from hashlib import file_digest
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

SOURCE = Path(__file__).resolve().parent / "sources/small-orders"


def main(mode):
    with TemporaryDirectory() as d:
        tmp = Path(d)
        env = {"PATH":os.defpath, "TMPDIR":d, "HOME":d, "LC_ALL":"C"}
        def run(*args):
            subprocess.run(args, env=env, cwd=tmp, check=True)
        if mode == "bounded":
            run(sys.executable,"-EB",SOURCE/"one-sided/replay.py",tmp,"--workers","2")
            for name in ("counts.tsv","two-errors.tsv"):
                assert (tmp/name).read_bytes() == (SOURCE/"one-sided"/name).read_bytes()
                print("Byte-identical:",name)
        elif mode == "order-eight":
            compiler = shutil.which("clang++") or shutil.which("c++")
            if not compiler:
                raise SystemExit("A C++20 compiler is required.")
            for name in ("bound","crosscheck","check_bounds"):
                run(compiler,"-std=c++20","-O3",SOURCE/(name+".cpp"),"-o",tmp/name)
            table=tmp/"cases.tsv"
            run(tmp/"bound","8",table)
            run(tmp/"crosscheck",table)
            run(tmp/"check_bounds")
            with table.open("rb") as source:
                checksum=file_digest(source,"sha256").hexdigest()
            assert checksum == "0863b66cd50e33b0a3bde1c24adf426f8129fdb82b25226336520615454eb2dc"
            print("Matches original inventory:",checksum)
        else:
            raise SystemExit("Use bounded or order-eight")


if __name__ == "__main__":
    main(sys.argv[1])
