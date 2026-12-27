"""Check the unequal-depth construction by solving the whole tree problem.

The solver takes adjacency lists. For each pair of oriented edges,
process the children of one endpoint in turn, recording the set of used
children at the other endpoint. Maximize over all pairs of starting
vertices for an unrestricted match. No depth constraint is used in the
solver itself. All examples and sample choices are deterministic.
"""

from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import histories, intersection, size, subsets


def edges(t):
    rows = []
    def visit(v):
        i = len(rows)
        rows.append([])
        for x in v:
            j = visit(x)
            rows[i].append(j)
            rows[j].append(i)
        return i
    visit(t)
    return rows


def solver(t,u):
    a,b = edges(t),edges(u)
    @cache
    def best(x,px,y,py):
        scores = {0:1}
        for i in a[x]:
            if i==px:
                continue
            old = scores.copy()
            for j,v in enumerate(b[y]):
                if v==py:
                    continue
                bit = 1<<j
                weight = best(i,x,v,y)
                for mask,score in old.items():
                    if not mask&bit:
                        target = mask|bit
                        scores[target] = max(scores.get(target,0),score+weight)
        return max(scores.values())
    def value(free):
        if free:
            return max(best(i,-1,j,-1) for i in range(len(a)) for j in range(len(b)))
        return best(0,-1,0,-1)
    return value


@cache
def shapes(n):
    """Unordered rooted trees with n vertices, with no repetitions."""
    def children(budget,minimum):
        if budget==0:
            yield ()
        for i in range(minimum,budget+1):
            for t in shapes(i):
                for rest in children(budget-i,i):
                    if not rest or size(rest[0])>i or t<=rest[0]:
                        yield (t,*rest)
    return tuple(children(n-1,1))


@cache
def height(t):
    return 1+max(map(height,t),default=-1)


def stem(x,t,length):
    for _ in range(length-1):
        t = (t,)
    return (x,t)


def experiments():
    small = 0
    for n in range(1,7):
        s = tuple(histories(n))
        assert len(s)==len(shapes(n))
        for t,u in product(s,repeat=2):
            solve = solver(t,u)
            for free in [False,True]:
                assert solve(free)==intersection(subsets(t)[int(free)],subsets(u)[int(free)])
            small += 1
    print(f"Adjacency solver agrees with leaf deletion on {small:,} small pairs.")
    tiny = sum((shapes(i) for i in (1,2,3)),())
    total = sampled = gains = exposed = 0
    for L in (2,3,4):
        for x,y,a in product(tiny,repeat=3):
            if height(x)+1>=L:
                continue
            left = stem(x,a,3*L)
            m = size(left)-L-size(y)
            if m>11:
                continue
            base = solver(x,y)(False)
            choices = [b for b in shapes(m) if height(b)<2*L]
            for j,b in enumerate(choices):
                right = stem(y,b,L)
                assert size(left)==size(right)
                solve = solver(left,right)
                fixed = solve(False)
                # The small pieces meet or their partners are swapped.
                straight = base + L + height(b)
                cross = 2 + height(x) + height(y)
                assert fixed==1+max(straight,cross)
                assert 1+base <= fixed <= base+4*L
                total += 1
                if j%37==0 or j==len(choices)-1:
                    free = solve(True)
                    assert free>=max(fixed,solver(a,b)(True))
                    upper = sum(solver(t,u)(True) for t in (x,a) for u in (y,b))
                    assert free<=4*L+upper
                    sampled += 1
                    gains += free>fixed
                if j==0:
                    exposed += 1
    assert gains>0 and exposed>0
    print(f"Unequal stems. Exact rooted formula on {total:,} equal-order pairs.")
    print(f"Free bounds on {sampled:,} selected pairs, including {gains:,} strict gains.")
    # With equal stems the formula that ignores the main pieces is false.
    a = ((),)*12
    both = stem((),a,2)
    assert solver(both,both)(False)==size(both)>1+4*2
    print("Equal-depth negative control violates the hidden-piece upper bound.")


def exponents():
    # Check both parameter regimes, all strictly interior pairs on a mesh.
    count = 0
    m = 40
    for i,j,l in product(range(1,m),repeat=3):
        if i>=j:
            continue
        z,w,g = F(i,m),F(j,m),F(l,m)
        alpha = max(1-w/g,(w-g)/(1-g))
        beta = g*(1-alpha)
        assert 0<=alpha<1 and beta>0
        assert (beta if w<=g else alpha+beta)==w
        if z<=beta:
            assert z/g<=1-alpha and z/g<1
        else:
            assert w>g and 0<z-beta<alpha
            assert z-beta+1-alpha<1
        if w<g:
            xi = w/2
            assert 0<xi<1-(w-xi)/g<1
        count += 1
    print(f"Exact fraction checks on {count:,} interior triples of exponents.")


if __name__=="__main__":
    experiments()
    exponents()
