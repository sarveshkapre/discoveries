"""Cross-check the sibling bound by integer tree isomorphism types.
Bits represent positive row lengths. Each child is a bit flip or a birth.
The multiset of child IDs (including repetitions) defines an exact ID.
"""
from functools import cache
from itertools import combinations

def shapes(total, cap):
    if not total:
        yield 0
    for part in range(1, min(cap, total) + 1):
        for tail in shapes(total-part, part-1):
            yield tail | (1 << part)

@cache
def moves(x):
    sources = (x | 1) & ~(x >> 1)
    out = []
    while sources:
        step = sources & -sources
        sources -= step
        out.append((x & ~step) | (step << 1))
    return tuple(out)

table = {}
@cache
def signature(x, depth):
    if depth == 0:
        return 0
    key = tuple(sorted(signature(t, depth-1) for t in moves(x)))
    return table.setdefault(key, len(table)+1)

@cache
def paths(x, depth):
    return 1 if depth == 0 else sum(paths(y, depth-1) for y in moves(x))

def check():
    assert __debug__
    for shape, expected in [((9,4), [3,9,28]), ((8,5), [3,9,27])]:
        v = sum(1 << j for j in shape)
        assert [paths(v,d) for d in (1,2,3)] == expected
    pairs = 0
    print('parent size,number of shapes,maximum first separating depth')
    for n in range(2,51):
        worst = count = 0
        for v in shapes(n,n):
            count += 1
            for x,y in combinations(moves(v),2):
                pairs += 1
                bound = 2*(n+1)+(n-1)//2
                d = next(i for i in range(1,bound+1) if signature(x,i)!=signature(y,i))
                worst = max(worst,d)
        if n>=6:
            assert (n-1)//3 <= worst <= bound
        if 12<=n<=45:
            assert worst == (n-1)//3   # Walker and Ahmed, Table 1
        print(n,count,worst,sep=',',flush=True)
    print('sibling pairs checked',pairs)

if __name__ == '__main__':
    check()
