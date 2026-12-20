"""Reconstruct and verify the lower bounds with C++20 and Python 3.10+.

Run python3 -I -B replay.py from this directory. No downloads or network.
Override the number of parallel checks with JOBS, and the compiler with CXX.
"""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import admission
import finite
import tail
from formula import affine_rows, terms


def source(k, kind, a, b):
    for index in range(a,b+1):
        if kind == "finite":
            yield " ".join(map(str, (index, *terms(index)[:k])))
        else:
            digits = [v for row in affine_rows(index)[1:k] for d in row for v in d]
            yield " ".join(map(str, (index, *digits)))


def produce(work, k, kind, a, b):
    data = "\n".join(source(k, kind, a, b)) + "\n"
    path = work / f"{kind}-{k}-{a}.tree"
    with path.open("wb") as out:
        subprocess.run([work / f"make{k}", kind], input=data.encode("ascii"),
                       stdout=out, check=True)
    return path


def check(job):
    work, k, kind, a, b = job
    path = produce(*job)
    verifier = finite if kind=="finite" else tail
    counts = verifier.verify(path, k, a, b)
    return counts


def compile_for(work, k):
    subprocess.run([os.environ.get("CXX","c++"), "-O3", "-std=c++20",
                    "-DPOSITION="+str(k), str(HERE/"produce.cpp"), "-o",
                    work/f"make{k}"], check=True)


def verify(work, jobs):
    with ProcessPoolExecutor(jobs) as pool:
        for k in range(4,8):
            compile_for(work, k)
            for name, start, stop, width in (("finite",1,1200,40),("tail",0,300,10)):
                ranges = [(work,k,name,a,min(a+width,stop)-1) for a in range(start,stop,width)]
                counts = list(pool.map(check, ranges))
                print(f"Position {k}, {name}: {sum(b for b,n in counts)} boxes,"
                      f" {sum(n for b,n in counts)} nodes.", flush=True)


if __name__ == "__main__":
    jobs = int(os.environ.get("JOBS", "3"))
    if jobs < 1:
        raise ValueError("JOBS must be positive.")
    admission.verify()
    with TemporaryDirectory(prefix="greedy-proof-") as root:
        verify(Path(root), jobs)
    print("All admission and minimality checks passed.")
