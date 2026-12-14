"""Reproduce the finite cutoff, admission, signs, and sharp descent rule.

For both sides of the verification, run reproduce.py. See the paper
for the mathematical argument.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seventh import EXCEPTIONS, ROOT, terms
from quasiperiod import canonical_rows, constituent, evaluate, read_data, sixth_rows
import uniform_upper

HIGH = {1,5,11,15,21}


def possible(weights, x, p, m):
    """Can x be represented with positive budget p and negative budget m?"""
    if len(weights) == 1:
        return -m <= x <= p
    a,b = weights[-2:]
    lower = max(-m, -((p*a-x)//b))
    upper = min(p, (x+m*a)//b)
    return any(possible(weights[:-1], x-z*b, p-max(z,0), m+min(z,0))
               for z in range(lower, upper+1))


def forbidden(w, h, x):
    return any(possible(w, s*x, h, h-s) for s in range(1,min(h,h*w[-1]//x)+1))


def shift(poly, a):
    """Coefficients in t of P(a+t), in ascending order."""
    return tuple(sum(comb(j,i)*poly[j]*a**(j-i) for j in range(i,len(poly)))
                 for i in range(len(poly)))


def compare(polys, threshold, negative):
    """Prove every signed difference on each whole ray, not just the grid."""
    M = len(polys)
    for r,p in enumerate(polys):
        start = threshold + ((r-threshold) % M)
        sign = -1 if negative(r) else 1
        left = shift(p,start)
        right = shift(polys[(r+1)%M],start+1)
        diff = tuple(sign*(b-a) for a,b in zip(left,right,strict=True))
        assert diff[0] > 0 and min(diff) >= 0, (r,start,diff)


def fifth_region(quartics):
    """Check the primitive layer construction and the two uniform bounds."""
    primitive = {}
    for n in range(1,100):
        x = terms(n)[4]
        u = x - ((n-1)//3)*(n-1)**3
        v = (n//3+1)*(n+1)**3 - x
        assert 4*n**3 <= 3*u <= 15*n**3 and n**3 <= 3*v <= 12*n**3
        primitive[n] = tuple(a-sum(z[i] for d,z in primitive.items() if n%d==0)
                             for i,a in enumerate((u,v)))
        assert min(primitive[n])>=0
    # Beyond 11 the exception at four disappears. Use coefficientwise
    # inequalities after h = 12+t, for all six constituents separately.
    for r in range(6):
        assert all(quartics[i]==quartics[r] for i in range(r,300,6))
        for side,lower,upper in ((-1,Q(4,3),5),(1,Q(1,3),Q(3,2))):
            # Open: (h/3 - ((r-1)%3+1)/3)(h-1)^3. Closed: (floor(h/3)+1)(h+1)^3.
            b = -Q((r-1)%3+1,3) if side<0 else 1-Q(r%3,3)
            box = [b*side, 3*b+Q(side,3), 3*side*b+1, b+side, Q(1,3)]
            gap = [side*(a-p) for a,p in zip(box,quartics[r],strict=True)]
            cube = [0,0,0,1,0]
            assert min(shift([a-lower*b for a,b in zip(gap,cube,strict=True)],12))>=0
            assert min(shift([upper*b-a for a,b in zip(gap,cube,strict=True)],12))>=0
    assert sum(Q(1,m**3) for m in (2,3,4,5))+Q(1,50) < Q(5,24)
    assert Q(3,2)*Q(5,24)+Q(4*66**2,100**3) < Q(1,3)
    print('Fifth-term region verified by exact divisor counts and polynomial bounds.')


def verify(scan):
    rows = [tuple(map(int, line.split()[:2])) for line in scan.read_text().splitlines()]
    assert [h for h,_ in rows] == list(range(1,1200))
    source = tuple(sixth_rows())
    digits = dict(read_data(ROOT/'fitted_digits.tsv'))
    P = {k: [] for k in range(2,8)}
    for r in range(300):
        all_rows = canonical_rows(r,source)[1:] + [digits[r]]
        for k in P:
            P[k].append(constituent(r,all_rows[:k-1]))
        # The fast evaluator and the polynomial representation have degree
        # at most k-1. Seven points per residue prove identity past exceptions.
        for n in range(1,8):
            h = 300*n+r
            values = terms(h)
            assert all(evaluate(P[k][r],h)==values[k-1] for k in P)
    assert len(set(P[7])) == 135
    for r,p in enumerate(P[7]):
        assert p[6] == (Q(46,675) if r%30 in HIGH else Q(224,3375))
    for step in (60,100,150):
        assert any(P[7][r] != P[7][(r+step)%300] for r in range(300))
    diff = {}
    for h,x in rows:
        values = terms(h)
        assert values[-1] == x and x > values[-2], (h,values,x)
        if evaluate(P[7][h%300],h) != x:
            diff[h] = x
        # Independent upper test, without carries or subset regions.
        assert not forbidden(values[:-1], h, x), h
        assert forbidden(values[:-1], h, x-1), h
    assert diff == EXCEPTIONS and len(diff)==42 and max(diff)==91
    assert diff[91]==40331906156 and evaluate(P[7][91],91)==40367109492
    for line in (ROOT/'scan.tsv').read_text().splitlines():
        h,x = map(int,line.split()[:2])
        assert rows[h-1]==(h,x)
    print('Finite search agrees on 1..1199. Exactly 42 exceptions, last h=91.')
    for k in range(2,7):
        compare(P[k],11,lambda r: False)
        assert all(terms(h)[k-1] < terms(h+1)[k-1] for h in range(1,11))
    assert all(P[6][r]==P[6][r%30] for r in range(300))
    assert P[6][3] == tuple(Q(x,90) for x in (-27,-18,0,-2,47,16))
    assert {r for r in range(30) if min(P[6][r])<0} == {3,9,15,17,21,27,28}
    assert P[4][0][2]==1 and P[4][1][2]==Q(3,2)
    assert P[5][0][3]==Q(5,6) and P[5][3][3]==Q(7,6)
    assert evaluate(P[5][4],4)==172 and terms(4)[4]==153
    fifth_region(P[5])
    print('Positions 2..6 strictly increasing. Coefficient and boundary tests passed.')
    compare(P[7],276,lambda r: r%30 in HIGH)
    early = [h for h in range(1,276) if rows[h][1] < rows[h-1][1]]
    assert all(rows[h][1]!=rows[h-1][1] for h in range(1,276))
    assert early == [245,251,261,271] and 275%30 in HIGH
    assert rows[244:246]==[(245,14981306408989),(246,14962890868513)]
    print('Early descents',early,'then exactly',sorted(HIGH),'mod 30 from h=276.')
    uniform_upper.verify()


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('Run python3 -I -B verify_seventh.py path/to/finite-scan.tsv')
    verify(Path(sys.argv[1]))
