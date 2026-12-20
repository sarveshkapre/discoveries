"""Exact period, threshold and monotonicity checks. No numerical interpolation."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formula import affine_rows, continuation, digits, terms, E, EXCEPTIONS


def expand(r):
    """Use n=(h-r)/300. Store rational coefficients in increasing degree."""
    w = [(Q(1),)]
    for row in affine_rows(r)[1:]:
        p = [Q(0)]*(len(row)+1)
        for (a,b), f in zip(row,w,strict=True):
            m = Q(a,300)
            c = b-r*m
            for j,x in enumerate(f):
                p[j] += c*x
                p[j+1] += m*x
        w.append(tuple(p))
    return w


def shift(p, h):
    return tuple(sum(comb(j,i)*p[j]*h**(j-i) for j in range(i,len(p)))
                 for i in range(len(p)))


def evaluate(p,h):
    return sum(c*h**i for i,c in enumerate(p))


def verify():
    P = [expand(r) for r in range(300)]
    for r,p in enumerate(P):
        for n in range(7):
            h = r+300*n
            assert continuation(h) == [evaluate(f,h) for f in p]
        assert p[5][-1] == Q(8,45)
        assert p[6][-1] == (Q(46,675) if r%30 in E else Q(224,3375))
        assert p[:6] == P[r%30][:6]
    assert len({p[6] for p in P}) == 135
    assert P[3][5] == tuple(Q(x,90) for x in (-27,-18,0,-2,47,16))
    assert {r for r in range(30) if min(P[r][5])<0} == {3,9,15,17,21,27,28}
    assert [P[r][6][5]*6750 for r in (0,60,100,1,151)] == [1867,1387,1411,1175,1775]
    actual = {h:terms(h)[6] for h in range(1,1200)
              if evaluate(P[h%300][6],h)!=terms(h)[6]}
    assert actual == EXCEPTIONS and actual[91] == 40331906156
    assert evaluate(P[91][6],91) == 40367109492
    assert evaluate(P[4][4],4) == 172 and terms(4)[4] == 153
    for k in range(2,8):
        base = 276 if k == 7 else 11
        for r in range(300):
            start = base + (r-base)%300
            sign = -1 if k==7 and r%30 in E else 1
            a = shift(P[r][k-1],start)
            b = shift(P[(r+1)%300][k-1],start+1)
            d = [sign*(y-x) for x,y in zip(a,b,strict=True)]
            assert d[0]>0 and min(d)>=0, (k,r,d)
        for h in range(1,base):
            sign = -1 if k==7 and h in (245,251,261,271) else 1
            assert sign*(terms(h+1)[k-1]-terms(h)[k-1])>0
    assert digits(245)[-2][::-1] == (130,65,50,147,197)
    assert digits(245)[-1][::-1] == (94,64,142,86,6,1)
    assert digits(246)[-1][::-1] == (92,53,124,88,19,96)
    assert terms(245) == (1,246,60271,7443468,1215766686,158536544509,14981306408989)
    assert terms(246)[-2:] == (161919506030,14962890868513)
    assert terms(245)[-1]-terms(246)[-1] == 18415540476
    print("Period 300, start 92, 135 sextics, 42 exceptions and every step sign passed.")


if __name__ == "__main__":
    verify()
