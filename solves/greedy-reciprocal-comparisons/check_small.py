"""Exact small-order examples. Python 3.10+, no dependencies."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def valid(A, h):
    assert A[0] == 0 and A == sorted(set(A))
    sums = {sum(t) for t in combinations_with_replacement(A,h)}
    assert len(sums) == comb(len(A)+h-1, h)


def check_greedy(A, h):
    # Bit i+q*M records i in pA-qA where M is the current maximum.
    # Replacing M by x in the index origin requires shifting by q*(x-M).
    # For the newly enlarged prefix the other two possibilities use x
    # either as a positive or a negative summand. Repetition is allowed.
    D = [[1]*h for _ in range(h+1)]
    for M,x in zip(A,A[1:]):
        # Each skipped candidate y must have s*y in hA-(h-s)A.
        # Test the s=1 case in parallel, then all remaining holes.
        missing = ((1 << (x-M-1))-1) & ~(D[h][h-1] >> (M*h+1))
        while missing:
            bit = missing & -missing
            y = M + bit.bit_length()
            assert any((D[h][h-s] >> (s*y+(h-s)*M)) & 1
                       for s in range(2,h+1)), (h,M,y)
            missing ^= bit
        if x == A[-1]:
            break
        for p in range(h+1):
            for q in range(h):
                D[p][q] <<= q*(x-M)
                if p:
                    D[p][q] |= D[p-1][q] << x
                if q:
                    D[p][q] |= D[p][q-1]
        assert D[h][0].bit_count() == comb(A.index(x)+h,h)


def mass(A):
    return sum(Fraction(1,x+1) for x in A)


def main():
    rows = json.loads(Path(__file__).with_name("examples.json").read_text())
    assert [r[0] for r in rows] == [3,4,5,6]
    for h,A,B,N in rows:
        valid(A,h)
        valid(B,h)
        check_greedy(A,h)
        assert N >= len(A) >= h
        tail = Fraction(N-len(A),A[-1]+2) + Fraction(
            h*h,(h-1)*comb(h,h//2)*comb(N,h-1))
        upper, lower = mass(A)+tail, mass(B)
        # Compare outward rounded endpoints, using only rational arithmetic.
        u = -((-10**9*upper)//1)
        l = (10**9*lower)//1
        assert u < l
        print(f'h={h}, lengths={len(A)},{len(B)}, N={N}, skipped={A[-1]+1-len(A)}, '
              f'greedy <= {u}/10^9 < {l}/10^9 <= alternative')


if __name__ == "__main__":
    main()
