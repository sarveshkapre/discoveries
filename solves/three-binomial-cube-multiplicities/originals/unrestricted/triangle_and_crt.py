"""Check the triangle identity and a high-span family surviving five congruence tests."""
from math import prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'residue-sieve'))
from sieve import certificate


def triangle(t):
    vals = (0, 1, 2, 3, t, 2*t, 3*t, 2+t, 1+2*t)
    assert len(set(vals))==9
    d = {s: prod(s-u for u in vals if u!=s) for s in vals}
    cleared = 3*d[1]**2*d[t]**2 - d[0]*d[2]*d[t]**2 - d[0]*d[2*t]*d[1]**2
    quartic = 77*t**4 + 95*t**3 - 396*t**2 + 95*t + 77
    factors = (t-2)*(t-1)**4*t**10*(t+1)**2*(2*t-1)
    assert cleared == -3840*factors*quartic


def all_pairs(points):
    if not points:
        yield ()
        return
    for j in range(1,len(points)):
        for rest in all_pairs(points[1:j]+points[j+1:]):
            yield ((points[0],points[j]),*rest)


if __name__=='__main__':
    # Products of four cardinal derivatives have degree at most 32.
    for t in range(11,44):
        triangle(t)
    print('PASS triangle polynomial identity at 33 distinct arguments (degree at most 32).')
    primes=(11,17,19,31,41)
    period=prod(primes)
    outlier=sum(r*(period//p)*pow(period//p,-1,p) for r,p in enumerate(primes))%period
    assert outlier==4221118 and period==4515863
    pts=(0,1,2,3,4,outlier)
    assert all(len({v%p for v in pts})==5 for p in primes)
    matchings=list(all_pairs(pts))
    assert len(matchings)==15 and all(certificate(pairs,67,(3,4)) for pairs in matchings)
    print(f'PASS all 15 pairings at normalized span {outlier:,}, independently excluded by full rank modulo 67.')
