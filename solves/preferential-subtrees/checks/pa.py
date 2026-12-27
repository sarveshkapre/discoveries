"""Small exact cross-checks. Uses only Python 3.10+ standard library.
A planted plane tree is its tuple of children. A free tree is represented
independently as a tuple of sets of neighbors, with arbitrary integer labels.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb

@cache
def size(t):
    return 1+sum(map(size,t))

@cache
def slots(t):
    if not t:
        return (((),),)
    s,r=t[0],t[1:]
    return (((),)+t,)+tuple((x,)+r for x in slots(s))+tuple((s,)+x for x in slots(r))

def roots(t,xs=()):
    if not t:
        yield xs
    else:
        s,r=t[0],t[1:]
        yield from roots(s,(xs+r,))
        yield from roots(r,(s,)+xs)

def fringes(t):
    yield t
    for c in t:
        yield from fringes(c)

@cache
def match(x,y):
    if not x or not y:
        return 1
    a=x[0]
    return max([match(x[1:],y)]+[match(a,v)+match(x[1:],y[:i]+y[i+1:]) for i,v in enumerate(y)])

def graph(t):
    g=[]
    def add(t,p):
        j=len(g)
        g.append(set())
        if p>=0:
            g[p].add(j)
            g[j].add(p)
        for c in t:
            add(c,j)
    add(t,-1)
    return tuple(map(frozenset,g))

def code(g,vs):
    def direct(v,p):
        return tuple(sorted(direct(u,v) for u in g[v]&vs if u!=p))
    return min(direct(v,-1) for v in vs)

def connected(t):
    # Enumerate every nonempty vertex subset, retain iff connected.
    g=graph(t)
    out=set()
    for mask in range(1,1<<len(g)):
        vs={i for i in range(len(g)) if (mask>>i)&1}
        if sum(len(g[v]&vs) for v in vs)==2*(len(vs)-1):
            out.add(code(g,vs))
    return out

def graphs(n):
    # Enumerate labelled increasing trees with probability numerator given
    # by the product of the attachment degrees, starting at the initial edge.
    out=Counter()
    for parents in product(*(range(j) for j in range(1,n))):
        g=[set() for _ in range(n)]
        val=1
        for j,p in enumerate(parents,1):
            if j>=2:
                val*=len(g[p])
            g[p].add(j)
            g[j].add(p)
        out[code(g,set(range(n)))]+=val
    return out

def wallis(n):
    return F(comb(2*n,n),4**n)

def planted(end):
    states=Counter({():1})
    history=[]
    for n in range(end):
        children=Counter()
        nxt=Counter()
        for t,count in states.items():
            assert size(t)==n+1 and len(slots(t))==2*n+1
            for c in t:
                children[c]+=F(count,states.total())*wallis(n)
            for x in slots(t):
                nxt[x]+=count
        predicted=Counter()
        for i,prev in enumerate(history):
            for c,count in prev.items():
                predicted[c]=F(count,prev.total())*(wallis(i)-wallis(i+1))
        assert predicted==children
        assert sum(size(c)**2*val for c,val in children.items())/wallis(n)==F((n+1)**2-1,3)
        print("planted",n+1,"shapes",len(states),"slot sequences",states.total())
        history.append(states)
        states=nxt

def test(end):
    planted(end)
    weight=Counter({((),()):1})
    pairs=0
    for n in range(2,end+1):
        counts=Counter()
        nxt=Counter()
        def order(t):
            return tuple(sorted(map(order,t)))
        for (a,b),count in weight.items():
            t=(a,)+b
            assert len(slots(a))+len(slots(b))==2*n-2
            rr=list(roots(t))
            assert len(rr)==n
            counts[min(map(order,rr))]+=count
            if n<end:
                for v in slots(a):
                    nxt[v,b]+=count
                for v in slots(b):
                    nxt[a,v]+=count
        assert counts==graphs(n)
        sub={t:connected(t) for t in counts}
        for x,y in product(counts,repeat=2):
            optimum=max(size(v) for v in sub[x]&sub[y])
            # Use an arbitrary fixed rooting of x. Only y can be re-rooted.
            assert optimum==max(match(u,v) for u in fringes(x) for v in roots(y))
        pairs+=len(counts)**2
        print("edge",n,"free trees",len(counts),"slot sequences",counts.total())
        weight=nxt
    print("all exact checks passed, ordered free-tree pairs",pairs)
if __name__=="__main__":
    test(9)
