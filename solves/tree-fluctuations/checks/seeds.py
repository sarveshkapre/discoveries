"""Stress tests for the two small-deviation arguments in the paper.

All scores below use connected sets computed by deleting leaves. In
particular they do not assume the star-path, chain or comb inequalities.
"""
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import histories, intersection, subsets


@cache
def score(t,u):
    return intersection(subsets(t)[1],subsets(u)[1])


def star(parts):
    return tuple(sorted((*parts[0],*parts[1:])))


def chain(parts):
    tree = parts[-1]
    for body in reversed(parts[:-1]):
        tree = tuple(sorted((*body,tree)))
    return tree


def forests(sizes, k, n):
    """Ordered family shapes with k parts, total size n."""
    if k == 1:
        for t in sizes[n]:
            yield (t,)
        return
    for j in range(1,n-k+2):
        for rest in forests(sizes,k-1,n-j):
            for first in sizes[j]:
                yield (first,*rest)


def descendants(t):
    yield t
    for child in t:
        yield from descendants(child)


def best_walk(t,weight):
    return weight(t) + max((best_walk(v,weight) for v in t),default=0)


def check_path(a,y,b):
    """A match with a chain of families can use two downward paths."""
    def f(t):
        return max(score(t,v) for v in b)
    assert score(a,y) <= 2*best_walk(a,f)


def check_star(x,a,b):
    """At most one component can enter the upward edge of the other host."""
    def g(t):
        return max(score(u,t) for u in a)
    arms = max(sum(g(child) for child in v) for v in descendants(b))
    assert score(x,b) <= 1+g(b)+arms


def at_depth(t,d):
    if d==0:
        yield t
    else:
        for child in t:
            yield from at_depth(child,d-1)


def compare(n,k,rows):
    tests = tight = 0
    for a,b in product(rows,repeat=2):
        x = star(a)
        y = chain(b)
        full = score(x,y)
        through = max(score(x,v) for v in b)
        along = max(score(u,y) for u in a)
        assert full <= through + 2*along
        tight += full==through+2*along
        for u in a:
            check_path(u,y,b)
        for v in b:
            check_star(x,a,v)
        # With the roots matched, the i-th chain position must meet depth i.
        root_score = intersection(subsets(x)[0],subsets(y)[0])
        levels = sum(max((intersection(subsets(t)[0],subsets(v)[0])
                          for t in at_depth(x,i)), default=0) for i,v in enumerate(b))
        assert root_score <= levels
        if k==n==3:
            assert through+along == 2 and full == 3
        tests+=1
    return tests,tight


def run():
    sizes = {n:tuple(histories(n)) for n in range(1,8)}
    count = exact = 0
    for n in range(2,8):
        for k in range(2,n+1):
            rows = tuple(forests(sizes,k,n))
            c,e = compare(n,k,rows)
            count+=c
            exact+=e
    print(f"{count:,} ordered star-path pairs of family lists through seven vertices.")
    print(f"{exact:,} attain the sum bound. Two path sides are necessary.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
