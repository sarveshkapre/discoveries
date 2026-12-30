"""Compare the output of the two Lean drivers with independent arithmetic.

Usage from the root directory: python3 -B checks/crosscheck.py
Optional arguments: path to the access log, then path to the votes log.
"""
from pathlib import Path
import sys
from elections import fixed, short_search
from jumps import value, direct


def rows(path,expected):
    data=[tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()]
    assert [row[0] for row in data]==expected, "unexpected or missing test indices"
    return data


def check(access,votes):
    a=direct(10**6)
    args=[1,2,95]+[10**q for q in (6,12,24,36,45,60,70,100)]
    for n,k,result in rows(access,args):
        expected = a[n] if n<len(a) else value(n,k+1)
        assert expected == result,(n,k,expected,result)
        print(f"Quet n={n}, depth={k}, digits={len(str(result))}, PASS")
    sizes=[1,2,3,4,5,24,42,341,342,343,344,364,452,2500,131071,131072,131073,10**6,10**9,10**12]
    for n,total in rows(votes,sizes):
        expected = min(fixed(n,j) for j in range(1,n+1)) if n<=10**6 else short_search(n)[0]
        assert expected == total,(n,total,expected)
        print(f"Election n={n}, cost={total}, PASS")
    print("All 11 recurrence and 20 election computations agree.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Re-enable assertions.")
    check(*(sys.argv[1:] or ['logs/lean-access.txt','logs/lean-votes.txt']))
