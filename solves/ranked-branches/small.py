"""Direct model checks, independent of the split and switch estimates."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial
from example import A, B, match, verify


def skeleton(a, mask):
    """Canonical encoding of a connected subset containing the root."""
    child = [[] for _ in range(len(a)+1)]
    for v in range(len(a),0,-1):
        if mask >> v & 1:
            if not (mask >> a[v-1] & 1):
                return None
            child[a[v-1]].append(tuple(sorted(child[v])))
    return tuple(sorted(child[0]))


def subtrees(a):
    return {s: m.bit_count() for m in range(1,2**(len(a)+1),2)
            if (s:=skeleton(a,m)) is not None}


def root_sizes(a):
    """Classify by the oldest nonroot ancestor, without sorting the tree."""
    roots = [0]
    for i,v in enumerate(a,1):
        roots.append(roots[v] if v else i)
    return tuple(sorted(Counter(roots[1:]).values()))


def check(n):
    arrays = list(product(*(range(v) for v in range(1,n))))
    lookup = {a:subtrees(a) for a in arrays}
    shapes = Counter(root_sizes(a) for a in arrays)
    for sizes, count in shapes.items():
        q = Q(1)
        for k, multiple in Counter(sizes).items():
            q /= (k**multiple)*factorial(multiple)
        assert Q(count,len(arrays)) == q
    for a in arrays:
        for b in arrays:
            common = lookup[a].keys() & lookup[b].keys()
            optimum = max(lookup[a][s] for s in common)
            assert (optimum==n) == (skeleton(a,2**n-1)==skeleton(b,2**n-1))
            for switched in (False, True):
                actual = match(a,b,switch=switched)
                verify(a,b,actual)
                assert len(actual) <= optimum and actual == sorted(
                    (y,x) for x,y in match(b,a,switch=switched))
    return len(arrays)**2


def sizes(a,b):
    return tuple(len(match(a,b,switch=x)) for x in (False,True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert sizes(A,B) == (8,11)
    # A larger two-level score can give a smaller full tree on a particular draw.
    assert sizes((0,0,1,3,1,4,2),(0,0,1,3,4,2,2)) == (7,6)
    # Ties, paths deeper than recursion limits, and <16 children on one side.
    assert sizes((),())==(1,1) and sizes((),(0,))==(1,1)
    assert sizes(tuple(range(2000)),tuple(range(2200)))==(2001,2001)
    assert sizes((0,)*30,(0,)*50)==(17,17) and sizes((0,)*30,(0,)*5)==(6,6)
    try:
        verify(A,B,[(0,0),(1,1),(2,1)])
    except AssertionError:
        pass
    else:
        raise AssertionError('A repeated vertex was accepted.')
    print('All ordered parent-array pairs through size 6:',sum(check(n) for n in range(1,7)))
    print('Both examples, symmetry, root partitions, embeddings and boundary checks passed.')
