"""Exact arithmetic for the three refinements in this edition."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt, prod
import json

from stopped_population import dot, kernel, outputs, terminal_states
from triple_marks import bound


def hit(m, load):
    p = load / m
    mu = (m-1)*p
    assert 1 <= mu <= 2 and 1 < load < 2
    g = min((11-2*mu)/24, (80-17*mu)/162)
    error = (load + 21*load**2/2 + 200*load**3/6) / isqrt(m)
    lower = load*(g+Q(4,81*m)) - error
    # Solve for the J-law by hand, then compute both constructions.
    f1, f2, f3 = load, m*(m-1)*p*p, m*(m-1)*(m-2)*p**3
    pm = (f3-2*f2+2*f1)/(m*(m-2)*(m-3))
    p3 = (f2-f1-m*(m-2)*pm)/3
    p2 = (f1-3*p3-m*pm)/2
    pj = {0:1-p2-p3-pm, 2:p2, 3:p3, m:pm}
    assert min(pj.values()) >= 0
    for r in range(1,4):
        assert sum(comb(j,r)*u for j,u in pj.items()) == comb(m,r)*p**r
    values = []
    for k in (2,3):
        t,s = divmod(m,k)
        rho = Q(m-1, t*k*(k-1)+s*(s-1))
        assert 0 <= rho <= 1
        empty = m-t-int(s>0)
        miss = sum(pj[j]*Q(comb(empty,j),comb(m,j)) for j in (2,3))
        values.append(1-pj[0]-rho*miss)
    upper = min(values)
    old, ref, _ = bound(m,p)
    assert ref == upper and lower <= upper
    return lower, upper, old, error


def decimal(x, digits=42, upper=False):
    n = x*10**digits
    v = str(-((-n)//1) if upper else n//1).zfill(digits+1)
    return v[:-digits]+'.'+v[-digits:]


def interval():
    # Synthetic marginal only. No empirical data enter this calculation.
    m = 2**256
    w = [comb(768,j)*5**j*3**(768-j) for j in range(226)]
    load = Q(m*sum(w), 8**768)
    assert m*sum(w[:-1])*2 < 8**768
    lo, hi, old, err = hit(m,load)
    assert Q(1,2) < old < lo <= hi and hi-lo < Q(5,10**37)
    e = Q(1,2**118)
    below = hit(m,Q(3,2)-e)[1]
    above = hit(m,Q(3,2)+e)[0]
    assert below < Q(1,2) < above
    cells = 0
    for n,ell in product(range(48,151),(Q(6,5),Q(3,2),Q(23,14),Q(9,5))):
        hit(n,ell)
        cells += 1
    return dict(load_floor=decimal(load),lower_floor=decimal(lo),upper_ceil=decimal(hi,upper=True),
                width_ceil=decimal(hi-lo,upper=True),error_ceil=decimal(err,upper=True),
                old_lower_floor=decimal(old),half_width="2^-118",below_ceil=decimal(below,upper=True),
                above_floor=decimal(above),other_sizes_and_loads=cells)


def slack():
    # Finite regressions for the symbolic inequalities proved in Lean.
    for k in range(2,251):
        b = [None]+[1-Q((k-1)**(r-1),k**r) for r in (1,2,3)]
        for j in range(1,41):
            d = Q((j==1)+max(0,j-3),96)
            assert b[min(j,3)]/j >= (3-j)*b[2]/2 + (j-2)*b[3]/3 + d
        for mu in (1,2):
            v = (2-mu)*b[2]/2+(mu-1)*b[3]/3
            if k >= 4:
                assert v >= Q(80-17*mu,162)+Q(1,400)+(k>=41)*Q(5,158)
        assert 158*(k-40) <= k*(k-1)
    count = 0
    for a in product((1,2,3),(1,2,3),range(41)):
        if a[0] == a[1]:
            continue
        h = [1-Q(1,i) if i else Q(0) for i in a]
        for r, floor in ((2,Q(1,72)), (3,Q(a[2],432))):
            diff = sum(x**r for x in h[:r])/r - prod(h[:r])
            assert prod(a[:r])*diff >= floor
            count += 1
    return dict(secant_checks=249*40, endpoint_checks=247*2, pair_and_triple_checks=count)


def stopped():
    row = outputs(20,17,True)
    a,b = [list(map(Q,row[key])) for key in ('law_plus','law_minus')]
    assert sum(a)==sum(b)==1 and not any(x*y for x,y in zip(a,b))
    P,R = [[dot(r,u) for r in kernel(20,17)] for u in (a,b)]
    ts = terminal_states(20,17)
    assert [t for t,x,y in zip(ts,P,R) if x!=y] == [(False,14),(False,15)]
    delta = Q(1001,120093060)
    assert P[ts.index((False,15))]==0 and R[ts.index((False,15))]==delta
    assert all(x==0 or y<=x for x,y in zip(P,R))
    assert sum(map(min,P,R)) == 1-delta
    u,v = (1-delta).as_integer_ratio()
    m = 83159
    assert 2*u**(m-1)>v**(m-1) and 2*u**m<=v**m
    return dict(minimum_at_three_quarters=m,terminal_pairs={
        str(t[1]):[str(x),str(y)] for t,x,y in zip(ts,P,R) if x!=y})


def signs():
    def p(k):
        return Q(comb(2*k,k),4**k)
    def potential(k):
        return Q(2*k+3,3)*p(k)**5
    assert all(p(i)**5 + potential(i+1)<=potential(i) for i in range(1,512))
    cap = p(1)**5 + potential(2)
    assert cap < Q(1,20) < p(1)**4
    return dict(failure_upper=str(cap),coverage_lower=str(1-cap),
                four_trial_failure_lower=str(p(1)**4))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Please enable assertions.')
    print(json.dumps(dict(rare=interval(),slack=slack(),scores=stopped(),signs=signs()),indent=2))
