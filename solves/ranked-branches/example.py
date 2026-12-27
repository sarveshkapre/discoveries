"""Two levels of branch sizes suffice. Run with Python 3.11 or newer.

A parent array has one entry per nonroot. Entry j-1 is the parent of j.
The output consists of matched vertex pairs. All comparisons are integral.
"""
from functools import lru_cache
from random import Random


def recursive(size, rng):
    return tuple(rng.randrange(i) for i in range(1, size))


def children(parents):
    size = [1] * (len(parents)+1)
    below = [[] for _ in size]
    for v in range(len(parents), 0, -1):
        p = parents[v-1]
        if type(p) is not int or not 0 <= p < v:
            raise ValueError('A parent label must be a smaller nonnegative integer.')
        size[p] += size[v]
        below[p].append(v)
    for row in below:
        row.sort(key=lambda x: (-size[x], x))
    return below, size


@lru_cache(maxsize=4096)
def price(product):
    """floor(1000 * product^(93/200)), by integer bisection."""
    target = 1000**200 * product**93
    lo, hi = 0, 1 << ((target.bit_length()+199)//200)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**200 <= target:
            lo = mid
        else:
            hi = mid
    assert lo**200 <= target < (lo+1)**200
    return lo


def match(first, second, *, switch=True, width=16):
    a, s = children(first)
    b, t = children(second)

    def score(i, j):
        return sum(price(s[x]*t[y]) for x,y in zip(a[i][:width], b[j][:width]))

    pending = [(0, 0)]
    pairs = []
    while pending:
        u, v = pending.pop()
        pairs.append((u,v))
        left, right = a[u][:width], b[v][:width]
        if switch:
            for r in (0,2,4):
                if min(len(left),len(right)) < r+2:
                    break
                i, j = left[r:r+2]
                k, l = right[r:r+2]
                if score(i,l) + score(j,k) > score(i,k) + score(j,l):
                    right[r], right[r+1] = l,k
        for i, j in zip(left,right):
            pairs.append((i,j))
            pending.extend(zip(a[i][:width], b[j][:width]))
    return sorted(pairs)


def verify(first, second, pairs):
    assert len(dict(pairs)) == len(set(y for _,y in pairs)) == len(pairs)
    direct = dict(pairs)
    assert direct[0] == 0
    for x,y in pairs:
        assert 0 <= x <= len(first) and 0 <= y <= len(second)
        if x:
            assert y and direct[first[x-1]] == second[y-1]


# Two children of sizes 6 and 5 in each tree. Their child sizes
# are (5), (2,2) on the left and (3,2), (4) on the right.
A = (0,0,1,3,4,5,6,2,8,2,10)
B = (0,0,1,3,4,1,6,2,8,9,10)


if __name__ == '__main__':
    for switched in (False, True):
        pairs = match(A,B,switch=switched)
        verify(A,B,pairs)
        print('Three-switch rule' if switched else 'Rank rule', len(pairs), pairs)
    rng = Random(2026)
    print('One draw per size, for illustration only')
    print('vertices   by rank   with swaps')
    for n in (100,1000,10000):
        x,y = recursive(n,rng),recursive(n,rng)
        results = [match(x,y,switch=m) for m in (False,True)]
        for pairs in results:
            verify(x,y,pairs)
        print(f'{n:8} {len(results[0]):9} {len(results[1]):12}')
