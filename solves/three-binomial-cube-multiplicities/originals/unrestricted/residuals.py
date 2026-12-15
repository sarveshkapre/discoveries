"""Replay the finite residual of both unbounded eliminations using the pinned two-cube checker."""
import csv
import io
from math import comb
from pathlib import Path
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parents[1]/'overlap64'/'two_cubes.cpp'


def total(n):
    return comb(comb(n,2)+2,3)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        verifier = work/'two_cubes'
        subprocess.run(['c++','-std=c++17','-O3',SOURCE,'-o',verifier],check=True)
        counts = [0]*25
        for group in ([],['complement']):
            unresolved = work/'remaining.tsv'
            raw = subprocess.check_output([verifier,'1','24',unresolved,*group],text=True)
            assert unresolved.read_bytes()==b''
            for row in csv.DictReader(io.StringIO(raw),delimiter='\t'):
                assert int(row['unresolved'])==0
                counts[int(row['span'])] += int(row['excluded'])
        assert all(counts[s]==total(s+1)-2*total(s)+total(s-1) for s in range(1,25))
        print(f'PASS fresh check of all {sum(counts):,} support multisets through span 24 containing every finite residual.')
