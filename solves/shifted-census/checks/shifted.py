"""Independent endpoint and row counts. Run with Python 3.10+ and assertions enabled."""
from itertools import combinations
from collections import defaultdict

def covers(v):
    # Append, or lengthen a row without meeting the row immediately above.
    if not v or v[-1]>1:
        yield v+(1,)
    for j,a in enumerate(v):
        if j==0 or a+1<v[j-1]:
            yield v[:j]+(a+1,)+v[j+1:]

def direct(v,k,mod=0):
    d={v:1}
    for _ in range(k):
        nxt=defaultdict(int)
        for state,m in d.items():
            for w in covers(state):
                nxt[w]+=m
        d={w:m%mod for w,m in nxt.items() if m%mod} if mod else dict(nxt)
    return d

def generator(v,p):
    for x in v:
        if x+p not in v:
            u=set(v)-{x}
            yield tuple(sorted(u|{x+p},reverse=True)),(-1)**sum(x<j<x+p for j in v)
    if p not in v:
        yield tuple(sorted(v+(p,),reverse=True)),(-1)**sum(j<p for j in v)
    for x in range(1,(p+1)//2):
        y=p-x
        if x not in v and y not in v:
            yield tuple(sorted(v+(x,y),reverse=True)),2*(-1)**(x+sum(x<j<y for j in v))

def apply(d,p):
    a=defaultdict(int)
    for v,b in d.items():
        for w,c in generator(v,p): a[w]+=c*b
    return {w:c for w,c in a.items() if c}

def row_totals(d):
    a=defaultdict(int)
    for v,b in d.items():a[len(v)]+=b
    return {l:c for l,c in a.items() if c}

def grouped(l,c):
    return {l+i:v for i,v in enumerate(c) if v}

def mod(d,p):
    return {w:c%p for w,c in d.items() if c%p}

def subsets(m):
    for k in range(m+1):
        yield from combinations(range(m,0,-1),k)

def verify():
    # Include parts across the boundary for the operator identity.
    checks=0
    for p in (3,5,7,11,13):
        for v in subsets(8):
            expected=apply({v:1},p)
            assert direct(v,p,p)==mod(expected,p),(v,p)
            checks+=1
    print('prime action against strict covers',checks,flush=True)
    checks=proj=0
    for p in range(3,27,2):
        m=p//2
        c=(-1)**m
        for v in subsets(m):
            l=len(v)
            odd=l%2
            sign=(-1)**l
            s=c-sign
            one=apply({v:1},p)
            two=apply(one,p)
            assert row_totals(one)==grouped(l,[odd,sign,s])
            assert row_totals(two)==grouped(l,[l,1,2*c*odd,2*sign*s,s*s-4*(m-l)])
            proj+=1
            if p in (3,5,7,11,13,17,19) and sum(v)<=11:
                assert direct(v,2*p,p)==mod(two,p),(v,p)
                checks+=1
    print('one and two projected actions, including odd composites',proj)
    print('twice prime action against strict covers',checks,flush=True)
    # Minimal time to acquire d more rows, observed by dynamic programming.
    tested=0
    for v in subsets(6):
        l=len(v)
        slack=[a-l+i for i,a in enumerate(v)]
        d={v:1}
        first={l:0}
        for k in range(1,20):
            u=defaultdict(int)
            for w,b in d.items():
                for z in covers(w): u[z]+=b
            d=u
            for j in set(map(len,d)): first.setdefault(j,k)
        assert all(first.get(l+r,20)==min(20,r*(r+1)//2+sum(max(0,r-j) for j in slack)) for r in range(9))
        tested+=1
    print('first-passage profiles through depth 19',tested)
    cases=0
    for p in (7,11,13,17):
        m=p//2
        for v in subsets(min(m,4)):
            n=0
            while n+max(v,default=0)<=m and n<=3:
                three=[sum(direct(v,n+s*p,p).values())%p for s in range(3)]
                R=sum(len(t)*c for t,c in direct(v,n).items())
                assert (5*R-(three[2]-2*(-1)**m*three[1]-three[0]))%p==0
                if v==(4,2) and p==13 and n in (0,2):
                    print("table",v,n,three,R)
                    assert (three,R)=={0:([1,1,0],2),2:([7,11,2],18)}[n]
                n+=1
                cases+=1
    print('three-count recovery checks',cases)
    print('All comparisons agree.')

if __name__=='__main__':
    assert __debug__
    verify()
