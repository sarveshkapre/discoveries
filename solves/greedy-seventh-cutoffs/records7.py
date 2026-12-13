"""Sharp records, digit compression and two independent inversion counts."""
from bisect import bisect_right
from collections import Counter
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from tables import canonical_rows, coefficients, constituent, read_data, sixth_rows
from seventh import ROOT, seventh
from verify_seventh import HIGH, shift


def high(h):
    return h % 30 in HIGH


def local_modulus(r):
    return 60 if high(r) else 150


def reduced():
    source = tuple(sixth_rows())
    digits = dict(read_data(ROOT / "fitted_digits.tsv"))
    polynomials = [constituent(r, canonical_rows(r, source)[1:] + [digits[r]])
                   for r in range(300)]
    affine = [tuple((a, 300*b-r*a) for a, b in digits[r]) for r in range(300)]
    for r in range(300):
        mod = local_modulus(r)
        assert mod == 300 // gcd(300, *(a for a, _ in affine[r]))
        for s in range(300):
            same = (s-r) % mod == 0
            assert same == (affine[s] == affine[r])
            assert same == (polynomials[s] == polynomials[r])
            assert same == (polynomials[s][1] == polynomials[r][1])
    assert Counter(Counter(polynomials).values()) == {2: 125, 5: 10}
    print("135 constituents. The linear coefficient identifies the entire polynomial.")
    print("Each of 10 repeats five times. Each of 125 repeats twice.")
    def period(f):
        return next(p for p in range(1, 301) if 300 % p == 0
                    and all(f(r) == f((r+p) % 300) for r in range(300)))
    periods = [period(lambda r: polynomials[r][i]) for i in range(7)]
    assert periods == [300]*6 + [30]
    print("Least coefficient periods, from degree 0 to degree 6", periods)
    # Pairwise checks for the two intercepts in the formal period proof.
    assert [i for i in range(300) if polynomials[i][0] == polynomials[0][0]] == [0, 150]
    assert [i for i in range(300) if polynomials[i][0] == polynomials[1][0]] == list(range(1,300,60))


def records():
    rows = list(coefficients())
    def below(a, b):
        assert min(a,b) >= 92
        l = shift(rows[a % 300], a//300)
        r = shift(rows[b % 300], b//300)
        assert l[0] < r[0] and all(x <= y for x,y in zip(l,r,strict=True))
    for h in range(1, 392):
        k = next(i for i in range(h+1,h+11) if high(i) == high(h))
        if h < 92:
            assert seventh(h) < seventh(k)
        else:
            below(h,k)
    # Every high position starts strictly above the preceding low position
    # except 1, the first position. The two monotonicity checks then suffice.
    for h in range(2, 393):
        if high(h):
            assert not high(h-1)
            if h-1 < 92:
                assert seventh(h-1) < seventh(h)
            else:
                below(h-1,h)
    for h in range(2101, 2401):
        if not high(h):
            k = next(i for i in range(h-1,h-10,-1) if high(i))
            below(h,k)
    best = 0
    low = []
    for h in range(1,2101):
        x = seventh(h)
        assert x > best or not high(h)
        if x > best and not high(h):
            low.append(h)
        best = max(best,x)
    assert len(low) == 707 and low[-1] == 2100
    print("Both color subsequences increase. Every high is a record.")
    print("Exactly 707 other records. The last occurs at 2100, value",best)


def crosscheck(stop=30000):
    # The first calculation only uses comparisons of integers.
    values = [seventh(i) for i in range(1,stop+1)]
    def sort_count(a):
        if len(a) <= 1:
            return a,0
        b,n = sort_count(a[:len(a)//2])
        c,m = sort_count(a[len(a)//2:])
        u = []
        i = 0
        for x in c:
            while i < len(b) and b[i] <= x:
                u.append(b[i])
                i += 1
            m += len(b)-i
            u.append(x)
        return u+b[i:],n+m
    _, pairs = sort_count(values)
    # The second uses the two-list theorem.
    highs = []
    count = 0
    for i,x in enumerate(values,1):
        if high(i):
            highs.append(x)
        else:
            count += len(highs)-bisect_right(highs,x)
    assert pairs == count
    print("Strict inversions among the first",stop,"values",pairs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    reduced()
    records()
    crosscheck()
