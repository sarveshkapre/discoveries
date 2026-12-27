"""Exhaustive spectral exchange test on *free* trees. Python 3.10+, no imports outside stdlib.
Centroids give one unlabelled representative. All decisions are exact, with assertions on.
Counts of free trees for a separate check follow OEIS A000055.
"""
from functools import cache
from math import gcd
from itertools import zip_longest
from sys import argv

orders = [0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320,48629,123867,317955,823065]

def families(r, limit, pool, start=0):
    if r == 0:
        yield ()
        return
    for i in range(start,len(pool)):
        m, t = pool[i]
        if m > min(limit,r):
            break
        for rest in families(r-m,limit,pool,i):
            yield (t,)+rest

def free(n):
    pool = []
    for s in range(1,n//2+1):
        layer = [(s,p) for p in families(s-1,s-1,pool)]
        pool.extend(layer)
    @cache
    def size(t):
        return 1+sum(map(size,t))
    for t in families(n-1,n//2,pool):
        if t and 2*size(t[-1])==n and t[-1]<t[:-1]:
            continue # two centroids, take one order of rooted halves
        yield t

def trim(a):
    k = len(a)
    while k and not a[k-1]:
        k -= 1
    return tuple(a[:k])

def sub(a,b,c=1):
    return trim([i-c*j for i,j in zip_longest(a,b,fillvalue=0)])

def pgcd(a,b):
    while b:
        while len(a)>=len(b):
            d = a[-1]
            a = sub([i*b[-1] for i in a],(0,)*(len(a)-len(b))+b,d)
            if a:
                h = gcd(*a)
                a = tuple(i//h for i in a)
        a,b = b,a
    return a

def at(p,u,bits):
    # polynomial at u/2^bits, scaled by 2^(degree*bits)
    v = 0
    shift = 0
    for a in reversed(p):
        v = v*u+(a<<shift)
        shift += bits
    return v

def test(T,n):
    edges = []
    adj = []
    def build(t):
        i = len(adj)
        adj.append(0)
        for a in t:
            j = build(a)
            adj[i] |= 1<<j
            adj[j] |= 1<<i
            edges.append((i,j,((1<<len(adj))-1)^((1<<j)-1)))
        return i
    build(T)
    assert len(adj)==n and len(edges)==n-1
    full = (1<<n)-1
    def indices(m):
        while m:
            a = m&-m
            yield a.bit_length()-1
            m ^= a
    @cache
    def F(m):
        # det(I - sqrt(x) A_m). In preorder the last vertex has at most one earlier neighbour.
        if not m:
            return (1,)
        j = m.bit_length()-1
        r = m^(1<<j)
        a = adj[j]&r
        assert a&(a-1)==0
        if not a:
            return F(r)
        return sub(F(r),(0,)+F(r^a))
    proper = [F((1<<k)-1) for k in range(n-1,1,-1)]
    f = F(full)
    def isolate(bits):
        l, h = 0,1<<bits
        while h-l>1:
            m = (l+h)//2
            if at(f,m,bits)>0 and all(at(p,m,bits)>0 for p in proper):
                l=m
            else:
                h=m
        if at(f,h,bits)==0:
            h+=1
        assert at(f,l,bits)>0 and all(at(p,l,bits)>0 for p in proper)
        assert at(f,h,bits)<0 and all(at(p,h,bits)>0 for p in proper)
        # The matrices at the two endpoints have zero and one negative eigenvalues.
        return l,h
    bits=36
    lo,hi=isolate(bits)
    @cache
    def sign(p):
        if not p:
            return 0
        a,b = lo,hi
        for k in (bits,72,144,288):
            if k>bits:
                a,b=isolate(k)
            pos=tuple(max(i,0) for i in p)
            neg=tuple(min(i,0) for i in p)
            if at(pos,a,k)+at(neg,b,k)>0:
                return 1
            if at(pos,b,k)+at(neg,a,k)<0:
                return -1
            if k==bits:
                g=pgcd(f,p)
                if at(g,a,k)*at(g,b,k)<0:
                    return 0
        raise AssertionError("refine isolator")
    @cache
    def top(m):
        nums = {i:F(m^(1<<i)) for i in indices(m)}
        best = []
        for i,t in nums.items():
            res = sign(sub(t,nums[best[0]])) if best else 1
            if res>0:
                best=[i]
            elif not res:
                best.append(i)
        return tuple(best)
    # At the original simple root, deleted cofactors are proportional to squared Perron entries.
    pr=top(full)
    v=pr[0]
    deg=[x.bit_count() for x in adj]
    delta=max(deg)
    tv=F(full^(1<<v))
    small=all(sign(sub(tv,F(full^(1<<u)),4))>=0 for u in indices(adj[v]))
    leaves=sum(deg[u]==1 for u in indices(adj[v]))
    bad=[]
    for i,j,m in edges:
        # A direct test of the unique maximizing endpoint on BOTH cut components.
        if top(m)==(j,) and top(full^m)==(i,):
            assert all(a in (i,j) for a in pr)
            bad.append(min(m.bit_count(),n-m.bit_count()))
    if bad and leaves and small:
        assert 1 in bad
    if 1 in bad:
        assert bad.count(1)==leaves
    # Independent check by all pairs of reattachment sites at small orders.
    if n<=10:
        check=[]
        def mul(p,q):
            ans=[0]*(len(p)+len(q)-1)
            for a,x in enumerate(p):
                for b,y in enumerate(q):
                    ans[a+b]+=x*y
            return trim(ans)
        for i,j,m in edges:
            u=full^m
            if all(sign(sub(mul(F(m),F(u)),(0,)+mul(F(m^(1<<s)),F(u^(1<<r)))))>0
                   for s in indices(m) for r in indices(u) if (s,r)!=(j,i)):
                check.append(min(m.bit_count(),u.bit_count()))
        assert check==bad
    F.cache_clear()
    sign.cache_clear()
    top.cache_clear()
    return (1,not bad,1 in bad,bool(bad) and 1 not in bad,len(pr)>1,deg[v]<delta and len(pr)==1,
            bool(bad) and small and bool(leaves))
    
def main(upto):
    print('n total sustainable leaf_bad only_internal principal_tie unique_below_delta leaf_test_fires')
    for n in range(3,upto+1):
        totals=[0]*7
        for t in free(n):
            totals=[x+y for x,y in zip(totals,test(t,n))]
        assert totals[0]==orders[n]==sum(totals[1:4])
        assert totals[2]<=orders[n-1]
        print(n,*totals,flush=True)

if __name__=='__main__':
    assert __debug__
    main(int(argv[1]) if len(argv)>1 else 19)
