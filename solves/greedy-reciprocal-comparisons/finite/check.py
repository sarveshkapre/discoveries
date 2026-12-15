"""Replay the finite certificates with Python 3.10+ and C++20.

No third-party packages. Run with assertions enabled. The only C++ input
comes from the validated positive terms of each proposed greedy prefix.
"""
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

ROOT = Path(__file__).resolve().parent


def unique(h, sequence):
    """Validity only, independent of greedy coverage. Search every possible
    largest count in a signed representation after cancellation."""
    assert sequence[:2] == [0,1]
    assert all(type(x) is int and 0 <= x <= 10**14 for x in sequence)
    assert all(x < y for x,y in zip(sequence,sequence[1:]))

    def reaches(i,target,p,q):
        # signed positive mass <= p and negative mass <= q
        if i == 1:
            return -q <= target <= p
        w,lower = sequence[i],sequence[i-1]
        lo = max(-q, -((p*lower-target)//w))
        hi = min(p, (target+q*lower)//w)
        for z in range(lo,hi+1):
            if reaches(i-1,target-z*w,p-max(z,0),q-max(-z,0)):
                return True
        return False

    for i in range(2,len(sequence)):
        for s in range(1,h*sequence[i-1]//sequence[i]+1):
            assert not reaches(i-1,s*sequence[i],h,h-s), (h,i,s)


@cache
def packing(i,h):
    p,q = h//2,h-h//2
    return sum(comb(i,j)*comb(p,j)*comb(i-j,k)*comb(q,k)
               for j in range(min(p,i)+1) for k in range(min(q,i-j)+1))


def tail(h,w,g):
    d = len(w)-1
    N = max(100,h+1,d+2)
    result = Fraction(h*h,(h-1)*comb(h,h//2)*comb(N,h-1))
    for i in range(d+1,N):
        minimum = max(w[-1]+(i-d)*g, (packing(i,h)+h-2)//h)
        result += Fraction(1,minimum+1)
    return result


def mass(seq):
    return sum(Fraction(1,x+1) for x in seq)


def check(rows):
    seen = set()
    for h,w,v,g in rows:
        assert type(h) is int and 3 <= h <= 200 and h not in seen
        assert type(g) is int and g >= 1 and 3 <= len(w) <= 61
        seen.add(h)
        unique(h,w)
        unique(h,v)
        surplus = mass(v)-mass(w)-tail(h,w,g)
        assert surplus > 0, (h,surplus)
        print(f"h={h}, greedy d={len(w)-1}, rival d={len(v)-1}, "
              f"surplus >= {surplus*10**18//1}/10^18 pending coverage",flush=True)
    assert rows
    with TemporaryDirectory() as work:
        executable = Path(work)/"cover"
        subprocess.run(["c++","-std=c++20","-O3",str(ROOT/"cover.cpp"),
                        "-o",str(executable)], check=True)
        for h,w,v,g in rows:
            inp = " ".join(map(str,[h,len(w)-1,g,*w[1:]]))+"\n"
            ans = subprocess.run([str(executable)],input=inp,text=True,
                                 check=True,capture_output=True).stdout.strip()
            assert ans == f"{h} {len(w)-1} {g}", (h,g,ans)
            print(f"h={h}, coverage verified, G>={g}",flush=True)
    print(f"Verified {len(rows)} records.")


if __name__ == "__main__":
    data = json.loads((ROOT/"finite.json").read_text())
    if sys.argv[1:]:
        selected = set(map(int,sys.argv[1:]))
        data = [r for r in data if r[0] in selected]
        assert selected == {r[0] for r in data}
    check(data)
