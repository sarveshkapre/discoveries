"""Exact field ranks and enumeration of antichains of nonempty sets."""

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def rank(rows, p, skip):
    """Rank after removing columns strictly before skip."""
    pivots = {}
    for line in rows:
        v = {i:x % p for i,x in line.items() if i >= skip and x % p}
        while v:
            i = max(v)
            if i not in pivots:
                a = pow(v[i], -1, p)
                pivots[i] = {j:y*a % p for j,y in v.items()}
                break
            a = v[i]
            for j,y in pivots[i].items():
                t = (v.get(j,0) - a*y) % p
                if t:
                    v[j] = t
                else:
                    v.pop(j,None)
    return len(pivots)

def antichains(n):
    """All antichains of nonempty subsets of [n], including empty family."""
    def grow(A,R):
        yield A
        for j,q in enumerate(R):
            # proper subsets come first in integer order
            yield from grow(A+(q,),[z for z in R[j+1:] if z&q!=q])
    yield from grow((), list(range(1,1<<n)))

def elts(x):
    return tuple(i for i in range(x.bit_length()) if x&(1<<i))

def maximal_private(n,f):
    for s in range(1<<n):
        if any(s&q==q for q in f):continue
        if all(s&(1<<i) or any((s|(1<<i))&q==q for q in f) for i in range(n)):
            yield elts(s)

def mins(f):
    return tuple(sorted(q for q in set(f) if all(q==t or q&t!=t for t in f)))
