"""Diagnostic coverage of public polynomial-multiplication questions with fixed wrap signs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb


def signed_envelope(degree, modulus, repetitions):
    assert degree >= 3 and modulus > degree and modulus % 2
    missed = [(Q(comb(2*k,k), 4**k))**repetitions for k in range(1, (degree-1)//2+1)]
    mean = sum(missed)
    squared = sum(p*p for p in missed)
    variance = mean - squared
    pairs = (mean*mean - squared)/2
    low = max(Q(0), 1-mean)
    high = min(1-max(missed), 1-mean+pairs, variance/(variance+mean*mean))
    return low, high, mean


def folded(a, b, q, signs):
    n = len(a)
    out = [0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            degree = i+j
            sign = 1 if degree < n else signs[degree-n]
            out[degree % n] += sign*x*y
    return tuple(c % q for c in out)


def high_coefficients(a, b, q):
    n = len(a)
    return tuple(sum(a[j]*b[d-j] for j in range(d-n+1,n)) % q
                 for d in range(n,2*n-1))


def tiny_checks():
    # Exact output collision count, uniformity conditional on fixed monic operand.
    n,q = 3,5
    masks = tuple(product((-1,1),repeat=n-1))
    for lower in product(range(q),repeat=n-1):
        a = lower+(1,)
        hist = Counter()
        for b in product(range(q),repeat=n):
            high = high_coefficients(a,b,q)
            hist[high] += 1
            assert len({folded(a,b,q,s) for s in masks}) == 2**sum(x != 0 for x in high)
        assert len(hist) == q**(n-1) and set(hist.values()) == {q}

    # Enumerate 16,384 signed pairs for n=7. Compare all pairs of full
    # coefficient distributions and all two-item suite probabilities by masks.
    n,q = 7,11
    operands = tuple(product((-1,1),repeat=n))
    hist = Counter(high_coefficients(a,b,q) for a,b in product(operands, repeat=2))
    denom = sum(hist.values())
    single = [Counter() for _ in range(n-1)]
    zero_masks = Counter()
    for items,count in hist.items():
        for i,x in enumerate(items):
            single[i][x] += count
        zero_masks[sum(1<<i for i,x in enumerate(items) if not x)] += count
    for i,j in combinations(range(n-1),2):
        joint = Counter()
        for items,count in hist.items():
            joint[items[i],items[j]] += count
        for (x,y),count in joint.items():
            assert count*denom == single[i][x]*single[j][y]
        assert len(joint) == len(single[i])*len(single[j])
    counts = Counter({(1<<(n-1))-1:1})
    for r in range(1,7):
        nxt = Counter()
        for old,w in counts.items():
            for mask,v in zero_masks.items():
                nxt[old & mask] += w*v
        counts = nxt
        exact = Q(counts[0],denom**r)
        lo,hi,mean = signed_envelope(n,q,r)
        assert lo <= exact <= hi
        assert Q(sum(m.bit_count()*v for m,v in counts.items()),denom**r) == mean


def study():
    tiny_checks()
    # Use sqrt(13)>3 and (central binomial / 4**k)**2 <= 1/(3k+1).
    upper = sum(Q(comb(2*k,k),4**k)**5 for k in range(1,5)) + Q(2,351)
    assert upper < Q(1,20)
    rows = []
    for r in range(1,7):
        lo,hi,mean = signed_envelope(256,3329,r)
        rows.append({'items':r, 'uniform_monic_separation':float((1-Q(1,3329**r))**255),
                     'signed_separation_interval':[float(lo),float(hi)],
                     'signed_expected_unresolved_positions':float(mean)})
    return {'all_degree_five_item_failure_upper_bound':str(upper),'degree_256':rows,
            'exhaustive_checks_passed':True}


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(study(),indent=2))
