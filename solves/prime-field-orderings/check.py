"""Check the zero-sum reduction, the two-step criterion and the finite arithmetic independently."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt


def prefixes(order, p):
    result = []
    total = 0
    for x in order:
        total = (total+x) % p
        result.append(total)
    return result


@cache
def zero_cycle(elements, p):
    assert sum(elements) % p == 0

    def extend(order, remaining, seen, total):
        if not remaining:
            return order
        for x in sorted(remaining):
            t = (total+x) % p
            if t in seen or (t == 0 and len(remaining)>1):
                continue
            trial = extend(order+(x,), remaining-{x}, seen|{t}, t)
            if trial is not None:
                return trial
        return None

    order = extend((),elements,set(),0)
    assert order is not None
    return order


def unpaired(elements, p):
    return {x for x in elements if -x % p not in elements}


def test_lift(elements, p):
    total = sum(elements) % p
    u_set = unpaired(elements,p)
    for u in sorted(u_set):
        v = (u-total) % p
        if v in u_set:
            continue
        if not v:
            cycle = zero_cycle(elements-{u},p)
            rotations = [cycle[i:]+cycle[:i] for i in range(len(cycle))] or [()]
            orders = [r+(u,) for r in rotations]
            assert any(len(set(prefixes(r,p))) == len(r) for r in orders)
        else:
            x, y = (u,v) if v not in elements else (-v%p,-u%p)
            replacement = (elements-{x})|{y}
            assert len(replacement)==len(elements) and len(unpaired(replacement,p))<=len(u_set)
            cycle = zero_cycle(replacement,p)
            i = cycle.index(y)
            order = (x,)+cycle[i+1:]+cycle[:i]
            assert set(order)==elements and len(set(prefixes(order,p)))==len(elements)
        return
    raise AssertionError('missing boundary element')


def verify():
    tested_sets = extensions = 0
    for p in (3,5,7,11,13):
        for size in range(p):
            for subset in combinations(range(1,p),size):
                a = frozenset(subset)
                if sum(a) % p:
                    test_lift(a,p)
                    tested_sets += 1
                elif a:
                    cycle = zero_cycle(a,p)
                    vertices = set(prefixes(cycle,p))
                    complement = set(range(p))-vertices
                    diffs = {(x-y)%p for x in complement for y in complement}
                    for u,t in combinations(set(range(1,p))-a,2):
                        if not (u+t)%p:
                            continue
                        found = False
                        for i in range(len(cycle)):
                            r = cycle[i:]+cycle[:i]
                            if any(len(set(prefixes(r+tail,p)))==len(r)+2 for tail in [(u,t),(t,u)]):
                                found = True
                                break
                        assert found == (u in diffs or t in diffs)
                        extensions += 1
    by_size = Counter()
    p = 47
    for raw in combinations(range(1,p),4):
        u = set(raw)
        neg = {-x%p for x in u}
        if sum(u)%p != 1 or u&neg:
            continue
        core = {s*(1-x)%p for s in (-1,1) for x in u}
        if core & (u|neg|{0}):
            continue
        by_size[len(core)] += 1
    assert by_size == {6:306,8:1496}
    n_sets = sum(count * 2**((p-1-8-size)//2) for size,count in by_size.items())
    assert n_sets == 69074944
    floors = [isqrt(n**n)//2**(n-1) for n in (13,14,15,20,22)]
    assert floors == [4248,12867,40389,19531250,278624678]
    signed = Counter({0:1})
    for step in range(-13,14):
        if step:
            signed += Counter({s+step:v for s,v in signed.items()})
    assert signed[0]-1 == 1300819
    print(f'Checked the lifting rule on {tested_sets} nonzero-total subsets and {extensions} two-step instances at primes 3, 5, 7, 11 and 13.')
    print(f'The normalized p=47 boundary has {by_size[6]} six-element cores and {by_size[8]} eight-element cores, yielding {n_sets:,} cases.')
    print('Smallest-counterexample determinant bound floors:', floors)
    print('Nonempty integer zero-sum subsets of the stated signed interval:', signed[0]-1)


if __name__ == '__main__':
    verify()
