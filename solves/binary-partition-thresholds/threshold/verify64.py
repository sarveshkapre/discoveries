# Python 3.9+. Keep every polynomial exactly, including trailing zeros.
from functools import lru_cache

def audit(h):
    @lru_cache(None)
    def children(P,b):
        a = list(P)
        for _ in range(h+32*b):
            a = [(x-y)%64 for x,y in zip(a+[0],[0]+a)]
        return tuple(a[::2]), tuple(a[1::2])

    def step(S,b):
        return frozenset(t for P in S for t in children(P,b))

    if h==23:
        U, past = frozenset([(1,)]), set()
        for b in (1,0,1):
            U = step(U,b)
        while U not in past:
            if any(P[0]==0 for P in U):
                raise ValueError('137')
            past.add(U)
            U = step(U,0)
        P = (1,)
        for j in range(9):
            P = children(P,(5>>j)&1)[(274>>j)&1]
        if P[0]!=32:
            raise ValueError('274')
    todo = [(frozenset([(1,)]), 5 if h==23 else -1)]
    seen = set(todo)
    for S,t in todo:
        if t!=0 and any(P[0]%32==0 for P in S):
            U = S
            for _ in range(6):
                U = step(U,0)
            if all(P[0] for P in U):
                raise ValueError((h,t))
        for b in (0,1):
            V = step(S,b)
            if any(P[0]==0 for P in V):
                continue
            w = t//2 if t>=0 and t%2==b else -1
            if (V,w) not in seen:
                seen.add((V,w))
                todo.append((V,w))
    return len(seen)

print(sum(audit(h) for h in range(1,33)))
