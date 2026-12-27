"""Decode finite unlabelled trees, using only successive child multisets.
This script is independent of the Lean proof and uses ordinary row lengths.
"""
from functools import lru_cache
from itertools import combinations

def children(t):
    # Decreasing, positive parts
    if not t or t[-1] != 1:
        yield t + (1,)
    for i, z in enumerate(t):
        if i == 0 or t[i-1] > z+1:
            yield t[:i] + (z+1,) + t[i+1:]

# The signatures and DAG below represent full unordered trees without
# expanding repeated subtrees. State 0 stands for an unexpanded tip.
book = {}
tree = [None]
@lru_cache(None)
def encode(t, d):
    if d == 0:
        return 0
    bag = tuple(sorted(encode(w,d-1) for w in children(t)))
    if bag not in book:
        book[bag] = len(tree)
        tree.append(bag)
    return book[bag]

# The following functions see no shape information.
@lru_cache(None)
def rank(v,n):
    if not n:
        return 1
    return sum(rank(w,n-1) for w in tree[v])

def identify(root,m,q):
    def tag(v):
        return (1 + rank(v,q)) % 2
    def old(v):
        return [w for w in tree[v] if tag(w) == tag(v)]
    def new(v):
        l = [w for w in tree[v] if tag(w) != tag(v)]
        assert len(l) <= 1
        return l
    @lru_cache(None)
    def probe(v,j,h):
        # Pair with a terminal weight that counts h old-row steps.
        if j == 0:
            if h == 0:
                return 1
            return sum(probe(w,0,h-1) for w in old(v))
        if j == 1:
            return sum(probe(w,0,h) for w in new(v))
        return probe(v,j-1,h+1) - sum(probe(w,j-1,h) for w in old(v))
    values = [probe(root,j,0) for j in range(1,m+1)]
    assert all(abs(x) <= 1 for x in values)
    return tuple(i for i in range(m,0,-1) if not values[i-1])

if __name__ == '__main__':
    assert __debug__
    m=7
    q=1
    while q<=2*m:
        q *= 2
    shapes = [t for l in range(0,m+1) for t in combinations(range(m,0,-1),l)]
    recovered=[]
    for t in shapes:
        root=encode(t,m+q)
        recovered.append(identify(root,m,q))
    assert recovered==shapes
    print("bound",m,"depth",m+q,"shapes exactly recovered",len(recovered))
    for b in range(2,21):
        L=(2*b+1,b)
        R=(2*b,b+1)
        assert encode(L,b-2)==encode(R,b-2)
        i,j=encode(L,b-1),encode(R,b-1)
        assert i!=j and rank(i,b-1)==rank(j,b-1)+1
        if b<=6:
            print(L,R,"first difference",b-1,"counts",rank(i,b-1),rank(j,b-1))
    print("exact first differences passed for all 2 <= b <= 20")
