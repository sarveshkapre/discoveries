"""Find switches of the optimum attachment site and count literal ties via the forest cofactors."""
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
    leaves = [F(full^(1<<i)) for i in range(n)]
    def bouquet(k):
        # positive definiteness above the spectrum of the base tree; 
        # identify the first value of x = 1/L^2 where some added
        # k-star achieves equality. The root of every comparison is simple here.
        nonlocal f,lo,hi
        cand=[sub(F(full),(0,)+v,k) for v in leaves]
        a,b=0,1<<bits
        polys=proper+[F(full)]+cand
        while b-a>1:
            mid=(a+b)//2
            if all(at(t,mid,bits)>0 for t in polys):a=mid
            else:b=mid
        assert all(at(t,a,bits)>0 for t in polys)
        if all(at(t,b,bits)>=0 for t in cand):
            b+=1
        assert all(at(t,b,bits)>0 for t in proper+[F(full)])
        hit=tuple(i for i,t in enumerate(cand) if at(t,b,bits)<0)
        assert hit
        p=cand[hit[0]]
        for i in hit[1:]:
            g=pgcd(p,cand[i])
            assert at(g,a,bits)*at(g,b,bits)<0
        return hit,a,b,p
    win=bouquet(1)
    switched=False
    if all(deg[i]!=delta for i in win[0]):
        new=bouquet(50)
        if set(new[0]).isdisjoint(win[0]):
            switched=(T,[(i,j) for i,j,m in edges],pr,win,new,F(full),leaves)
    F.cache_clear()
    sign.cache_clear()
    top.cache_clear()
    return len(win[0])>1,switched

if __name__=="__main__":
 assert __debug__
 shown=False
 for n in range(2,15):
    count,change=0,0
    for t in free(n):
        tie,d=test(t,n)
        count+=tie
        if d:
            change+=1
            if not shown:
                print(n,'one example',d,flush=True)
                shown=True
    print(n,orders[n],count,orders[n]-count,change,flush=True)
