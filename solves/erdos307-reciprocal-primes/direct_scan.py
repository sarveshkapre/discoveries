"""A second enumeration of the bounded 60-prime sector, using Python integers.

Use Python 3.11+ with assertions. This calculation is independent of the Rust
arithmetic and bucket indexing. It iterates over possible tail primes directly.
"""

from array import array
from bisect import bisect_right
from fractions import Fraction
from math import isqrt, prod


def primes(limit):
    ok = bytearray(b'\1') * (limit+1)
    ok[0:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if ok[p]:
            ok[p*p::p] = b'\0'*((limit-p*p)//p+1)
    return array('I', (i for i, b in enumerate(ok) if b))


def main():
    limit = 113_698_668
    ps = primes(limit)
    data = list(ps[:110])
    assert data[-1] == 601 and ps[110] == 607 and ps[58] == 277
    assert ps[-1] == 113_698_667 and ps[26] == 103
    s = [Fraction()]
    for p in data:
        s.append(s[-1] + Fraction(1, p))
    assert (2-s[57])*607 > 3 and (2-s[58])*1588 > 2
    assert s[61] - Fraction(1,103) < 2
    # Each prime's bit vector marks its nonsquares at the forced odd primes.
    # Its own residue is skipped by assigning bit zero there.
    table = []
    for j, p in enumerate(ps[1:27]):
        squares = {b*b % p for b in range(p)}
        table.append((p, [0 if v in squares else 1 << j for v in range(p)]))
    signatures = array('I', (sum(v[b % p] for p, v in table) for b in ps))
    print('indexed',len(ps),'primes',flush=True)
    force = 0
    for x in signatures[:27]:
        force ^= x
    L = prod(data)
    weights = [L//p for p in data]
    prefix = [0]
    for value in weights:
        prefix.append(prefix[-1]+value)
    assert 2*L > prefix[58]
    mass_bases = families = bases = exact_pairs = 0
    qmax = pmax = 0
    emitted = []

    def grow(start, count, need, mask, target):
        # need/L is the current deficit. A branch takes the next
        # index i, so the count-1 remaining entries are larger.
        nonlocal mass_bases, families, bases, exact_pairs, qmax, pmax
        if count:
            for i in range(start, 111-count):
                # The first count-1 weights and three copies of the
                # smallest possible last entry dominate all completions.
                if prefix[i+count-1]-prefix[i]+3*weights[i+count-1] <= need:
                    break
                grow(i+1, count-1, need-weights[i], mask | (1<<i),
                     target ^ signatures[i])
            return
        mass_bases += 1
        a = max(start, bisect_right(ps, L//need))
        for i in range(a, bisect_right(ps,(2*L-1)//need)):
            q = ps[i]
            cap = (q*L-1)//(need*q-L)
            assert cap <= limit
            j = i+1
            if ps[j] > cap:
                continue
            bases += int(i == a)
            families += 1
            qmax, pmax = max(q,qmax), max(cap,pmax)
            end = bisect_right(ps, cap, j)
            exact_pairs += end-j
            value = target ^ signatures[i]
            # No search over pairs in a signature bucket. Scan every
            # prime in the exact admitted interval, including both ends.
            for h in range(j,end):
                if signatures[h] == value:
                    emitted.append((mask, q, ps[h]))

    grow(27, 31, 2*L-prefix[27], (1<<27)-1, force)
    print('bases before and after testing the tails', mass_bases, bases)
    print('families', families, 'pairs', exact_pairs)
    print('largest q and integer p ceiling', qmax, pmax)
    assert (mass_bases,bases,families) == (2781524,2187973,17008215)
    assert (qmax,pmax,len(emitted)) == (1579,113698668,8)
    for mask,q,p in sorted(emitted):
        support = [a for j,a in enumerate(data) if mask >> j & 1]+[q,p]
        assert len(support)==60 and support[-3] < q < p
        big = prod(support)
        assert sum(big//v for v in support)>2*big
        fail = next(v for v in support if v>2 and
                    pow(big//v,(v-1)//2,v)!=1)
        print(f'candidate {mask:028x}:{q}:{p} qr_failure={fail}')


if __name__ == '__main__':
    main()
