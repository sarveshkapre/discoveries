"""Cross-check rainbow.log independently without importing the first checker.
Uses only integer products, a second shadow implementation and binary search.
Small families are expanded directly with the first triple fixed. See also
the Lean proofs for the exceptional rows at 9 and 11.
"""
from math import comb as C, factorial as fact
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def low_orders(r):
    W = (1 << r)-1
    edges = [e for e in range(W) if e.bit_count()==2]
    triples = [t for t in range(W) if t.bit_count()==3]
    joins = {}
    singletons = [1<<j for j in range(r)]
    indices = {v:i for i,v in enumerate(singletons+edges)}
    for t in triples:
        other = W-t
        join = [(x,t-x) for x in singletons if x&t]
        join += [(x,other-x) for x in (singletons if r==6 else edges) if not x&t]
        joins[t] = [(indices[x],indices[y]) for x,y in join]
    mx = [len(indices)] + [0]*16
    total = [1] + [0]*16
    def visit(t, rest, n, groups):
        groups = groups.copy()
        for a,b in joins[t]:
            x,y = groups[a],groups[b]
            if x != y:
                groups = [v if v!=x else y for v in groups]
        parts = len(set(groups))
        total[n] += 1
        mx[n] = max(mx[n],parts)
        if n <= 2:
            assert parts-len(set(groups[:r])) <= {6:[0,9,5],7:[0,15,10]}[r][n]
        eligible = [x for x in rest if t & x]
        for j,u in enumerate(eligible):
            visit(u, eligible[j+1:], n+1, groups)
    # Every nonempty family can be relabelled to contain {0,1,2}.
    visit(7,triples[1:],1,list(range(len(indices))))
    assert [v for v in mx if v] == {
        6:[21,15,10,6,6,3,3,1,1,1,1],
        7:[28,22,17,13,11,8,7,7,4,4,4,2,2,2,2,2]
    }[r]
    print('order',r,'families with first triple fixed',sum(total)-1)


def upper(hi,pred):
    # pred(0) holds; the last true input lies in [0,hi].
    lo = 0
    while lo < hi:
        mid = (lo+hi+1)//2
        if pred(mid):
            lo = mid
        else:
            hi = mid-1
    return lo


def audit(r,first,last,steps):
    k = r//2
    m = r-k
    B = C(r,k)*k//r
    N = [C(r,i) for i in range(r+1)]
    # Z counts permutations. Scale every term by Den, which also clears u,v.
    n = N[k-1]
    den = n*n*fact(r)
    weights = [min(n,z) for z in N]
    costs = [0]*(k+1)
    for a in range(1,k+1):
        for j in range(a,k+1):
            w = 2*B*weights[a]*weights[j]*fact(a)
            if a <= j-a:
                costs[j-a] = max(costs[j-a],w*fact(j-a)*fact(r-j))
            d = r-j-a
            if d >= a:
                p = min(d,a+j)
                costs[p] = max(costs[p],w*fact(j)*fact(d))
    allowance = sum(val*(N[i] if i!=m else B) for i,val in enumerate(costs))
    # Arithmetic function by smallest-factor recurrence.
    cs = [0,0]
    for x in range(2,m+1):
        p = next(y for y in range(2,x+1) if x%y == 0)
        cs.append(cs[x//p]+1+(p>3))
    c = cs[m]
    u,v = 2*B*den//n, 2*B*den//N[k]
    def allowed(t):
        return 16*k*(u*(t+c)+v*(B-t)-den*B-allowance) <= den*t
    assert first<B and allowed(first) and not allowed(first+1)

    # Initial segments of j-sets ordered by largest element. Decompose
    # according to whether the last vertex occurs, decreasing the universe.
    tab = [[C(v,j) for j in range(r+2)] for v in range(r+1)]
    def lower(x,j):
        ans = 0
        for vtx in range(r,-1,-1):
            if x==0:
                return ans
            if tab[vtx][j] and x>=tab[vtx][j]:
                x -= tab[vtx][j]
                ans += tab[vtx][j-1]
                j -= 1
        raise AssertionError
    def count(t,a):
        # Use denominator B*N[a]*N[k]*C(k,a)*k for the spectral test.
        Ltop = a*(a-1)*m*(m-1)*(r-2*(m-k))
        Lbot = k*(k-1)*(r-a)*(r-a-1)*r
        M = k*N[k]*C(k,a)
        E = k*N[k-a] if 2*a <= k else 0
        if m!=k:
            E += (m-a)*N[m-a]
        def ok(f):
            a0 = (B-t)*f*M-B*N[a]*E
            return a0<=0 or a0*a0*Lbot <= t*(B-t)*Ltop*f*(N[a]-f)*M*M
        return upper(N[a],ok)

    t = first
    for step in range(steps):
        if r == 9:
            assert t == 39 and steps == 1
            # The separate reduction to 4 is checked in RainbowSmall.lean.
            t = 4
        elif r == 11 and t <= 19:
            assert t >= 12
            t = 11
        else:
            S = sum(count(t,a) for a in range(1,m//2+1))
            G = N[k] - (B-t) - (lower(B-t,m) if m!=k else B-t)
            M = upper(N[k-1],lambda v:lower(v,m+1)<=t)
            T = upper(N[k-1],lambda v:lower(v,m+1)<=G)
            b = r//3
            if b>m//2:
                M += (T-M)*N[b]//N[k-1]
            nxt = M+S+t//(16*k)-c
            assert 0<=nxt<t
            t = nxt
    assert t==last

    x = m+1
    while C(x,m)*k < r*t:
        x+=1
    assert (x-m)*16*r < (m+1)*(16*k-1)
    if k==m:
        bad=t
    elif r<=17:
        bad=max(t+s for s in range(B*m//r+1)
                if lower(s,k)<=s+t and m*(B+s-lower(s,k))>=r*s)
    else:
        assert r*k*t <= C(r-3,k)
        bad=k*t
    assert 7*bad<B
    for a in range(1,m//2+1):
        if k==m:
            assert C(r-a-1,k-a) > (1+(a==1))*bad
        else:
            assert C(r-a-1,k-a)>bad
            assert (C(r-3,k-2) if a==1 else C(r-a-2,m-a))>bad

def large():
    for k in [64,65,66]:
        for r in [2*k,2*k+1]:
            B = C(r-1,k-1)
            assert (k+3)*C(r,r//3)<B
            if k<66:
                assert 24*k**3*C(r,(r-k)//2)<B
    assert 729*66**6*67**2<1024*64**8
    assert 16*66**8<27*64**8
    print('large-order bases and growth factors passed')


if __name__=='__main__':
    low_orders(6)
    low_orders(7)
    rows = [list(map(int,line.split())) for line in
            Path(__file__).with_name('rainbow.log').read_text().splitlines()[5:]]
    assert [row[0] for row in rows]==list(range(8,128))
    for row in rows:
        audit(*row)
    print('verified',len(rows),'orders and',sum(row[-1] for row in rows),'updates')
    large()
