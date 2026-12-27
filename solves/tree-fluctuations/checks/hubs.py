"""Check the two adjustable stars against a direct connected-set optimum.

Generate every ordered list of family shapes with the requested total.
The optimum on each complete pair is computed by leaf deletion. Test
the assignment bounds and a stronger certificate for a forced alignment
which also covers examples too small for the uniform error budget.
"""
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite import at_each_root, histories, intersection, subsets
from seeds import chain, descendants, forests, score, star


@cache
def rooted(t,u):
    return intersection(subsets(t)[0],subsets(u)[0])


@cache
def assignment(a,b):
    """All arms of b have partners. The larger list is a."""
    if not b:
        return 0
    return max(rooted(x,b[0])+assignment(a[:i]+a[i+1:],b[1:])
               for i,x in enumerate(a))


def attached(t,u):
    return tuple(sorted((*t,u)))


def hub_parts(b,j,h):
    r = (len(b)-2)//2
    assert 0 <= j <= r and 0 <= h <= r
    left = b[2:2+j]
    right = b[2+r:2+r+h]
    unused = b[2+j:2+r]+b[2+r+h:]
    t = star((b[0],*left))
    u = star((b[1],*right))
    v = chain(unused) if unused else None
    full = attached(t,u)
    if v is not None:
        full = attached(full,v)
    return left,right,t,u,v,full


def compare(a,b):
    x = star(a)
    k = len(b)
    r = (k-2)//2
    left = [assignment(a[1:],b[2:2+i]) for i in range(r+1)]
    right = [assignment(a[1:],b[2+r:2+r+i]) for i in range(r+1)]
    bound = max(score(x,q) for q in b)
    for f in (left,right):
        assert f[0] == 0
        assert all(0 <= u-v <= bound for v,u in zip(f,f[1:]))
    pairs = force = gain = ties = 0
    for j,h in product(range(r+1),repeat=2):
        ls,rs,t,u,v,full = hub_parts(b,j,h)
        first = max(score(w,t) for w in a)
        second = max(score(w,u) for w in a)
        path = max((score(w,v) for w in a),default=0) if v is not None else 0
        lim = max(first,second,path,bound)
        for block,arms,f,c in ((t,ls,left[j],first),(u,rs,right[h],second)):
            assert 1+f <= rooted(x,block) <= score(x,block)
            assert score(x,block) <= f+bound+c
            assert f == assignment(a[1:],arms)
        if v is not None:
            assert score(x,v) <= bound+2*path
        a0 = rooted(x,full)
        a1 = score(x,full)
        assert left[j]+1 <= a0 <= left[j]+7*lim
        assert max(left[j],right[h])+1 <= a1 <= max(left[j],right[h])+7*lim
        # When the roots are not paired a full match can pair c to
        # the second hub or neither. The first star then costs <= first
        # if the centre is in the second star, and <= first+bound otherwise.
        spare = 0 if v is None else score(x,v)
        without = max(first+score(x,u), first+bound+second)+spare
        if a0!=a1:
            assert a1 <= without
        if a0>without or left[j]>right[h]+7*lim:
            assert a1==a0
            force+=1
        pairs+=1
        gain+=a0!=a1
        ties+=a0==a1
    return pairs,force,gain,ties


def run():
    sizes = {n:tuple(histories(n)) for n in range(1,9)}
    total = [0,0,0,0]
    for n in range(4,9):
        for k in range(4,n+1):
            rows = tuple(forests(sizes,k,n))
            for a,b in product(rows,repeat=2):
                for i,z in enumerate(compare(a,b)):
                    total[i]+=z
    assert (total[0],total[2],total[3]) == (108016,39378,68638)
    print(f"{total[0]:,} two-hub comparisons through eight vertices.")
    print(f"{total[2]:,} strict gains and {total[3]:,} equal scores.")
    # Large witness for the 7L certificate. Every family is a singleton.
    # The largest common subtree of a star and any tree is a star.
    # The other tree has a unique vertex of maximum degree.
    k = 22
    j = (k-2)//2
    h = 0
    f0,f1 = j,h
    lim = 1
    assert f0 > f1+7*lim
    _,_,_,_,_,tree = hub_parts(((),)*k,j,h)
    degree = max(len(y) for y in at_each_root(tree))
    assert degree == len(tree) == 2+j
    assert max(len(y)+1 for w in tree for y in descendants(w)) == 2
    print(f"Forced equality at k={k}. Both scores are {1+degree}.")
    _,_,_,_,_,other = hub_parts(((),)*k,h,j)
    assert len(other)==2 and max(len(y) for y in at_each_root(other))==11
    print("Reversing the groups gives a rooted score of 3 and a free score of 12.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
