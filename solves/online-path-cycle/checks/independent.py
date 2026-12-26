"""Reconstruction from README. No import from the other dealer or its tests.
A signed token +/-k denotes a pad. +/- (100+k) denotes an evaluation at k.
We treat the evaluations as FREE symbols during the access check.
"""
from functools import cache
from itertools import permutations, combinations
from collections import Counter

def paths():
    for p in permutations(range(6)):yield p+(6,)

def edges(p):
    return frozenset(tuple(sorted((u,v))) for u,v in zip(p,p[1:]+p[:1]))

def key(p,t):
    return t,sum(1<<(7*v+u) for u,v in edges(p) if v<=t)

def shift(r,j):
    assert all(abs(x)<100 for x in r)
    return r+(100+j,)

def minus(r):return tuple(-x for x in r)

@cache
def give(i,es):
    assert all(0<=a<b<=i for a,b in es)
    N=[set() for _ in range(i+1)]
    for a,b in es:N[a].add(b);N[b].add(a)
    X=[give(j,frozenset(e for e in es if e[1]<=j)) for j in range(i)]
    pair=i>=4 and all(len(N[j]&set(range(4)))==1 for j in range(4))
    holders={}
    for j,share in enumerate(X[:4 if pair else 5]):
        for row in share:
            t,*extra=row
            assert 4<=t<=52 and extra in ([],[100+t])
            holders.setdefault(t,{})[j]=row
    def get(a,*b):
        return [h[a] for t,h in sorted(holders.items()) if h.keys()=={a,*b}]
    def sole(*v):
        x,=get(*v)
        return x
    def mate(v):return next(iter(N[v]&set(range(4))))
    if pair and len(N[4]&set(range(4)))==1:
        d,=N[4]&set(range(4));c=mate(d)
        a,b=sorted(set(range(4))-{c,d})
        if i>4:
            # Identify the endpoint paired to C even when the other connector came first.
            first=N[5]&set(range(5))
            if (a in first)!=(c in first):a,b=b,a
        U,V=get(a,b),get(b,a)
        W,Z=get(c,d),get(d,c)
        sign=lambda row:row if a<b else minus(row)
        if i==4:
            R=[sole(a,d)+U[0],sole(b,d)+minus(V[0]),shift(sole(d),53),*W[:2],(37,),(38,)]
        elif c in N[i]:
            R=[shift(sole(a,c),54),shift(sole(a),55),V[1],V[3],shift(sole(c),56),*Z[2:]]
        else:
            R=[sole(b,d)+minus(sign(U[0])),sole(b,c)+U[1],U[2],shift(sole(b),57),
               sole(d),shift((37,),58),shift((38,),59)]
    elif pair:
        if i==4:
            a,d=sorted(N[4])
            R=[shift(sole(a,d),53),shift(sole(a),54),shift(sole(d),55),
               *get(mate(a),a)[:2],*get(mate(d),d)[:2]]
        else:
            b,=N[5]&set(range(4));a=mate(b);d,=(N[4]&set(range(4)))-{a};c=mate(d)
            if i==5:
                R=[shift(sole(b,c)+sole(b,d),56),shift(sole(b),57),*get(a,b)[2:],sole(c),(44,),(45,)]
            else:
                R=[shift(sole(c),58),shift(sole(a,c)+sole(b,c),59),*get(d,c)[2:],
                   sole(b),shift((44,),60),shift((45,),61)]
    elif i<=4:
        R=[]
        def reuse(vs,num):
            r=get(*vs)
            assert len(r)>=num>=0
            for (t,*_) in r[:num]:
                versions={bool(len(holders[t][a])-1)^(a in N[i]) for a in vs}
                flip,=versions
                R.append((t,100+t) if flip else (t,))
        if len(N[i])==2:reuse(sorted(N[i]),1)
        for u in sorted(N[i]):
            k=5-len(N[i])
            if N[u]-{i}:
                v,=N[u]-{i}
                own=min(k-2,len(get(u)))
                reuse([u,v],k-own);k=own
            reuse([u],k)
        if len(N[i])<2:
            live={i}
            for _ in range(i):live|=set().union(*(N[j] for j in live))
            for j in range(i):
                if j not in live and len(N[j])<2:reuse([j],1)
        R.extend((4+7*i+j,) for j in range(len(R),7))
    else:
        old=[N[v]&set(range(5)) for v in range(5)]
        ends={a for a in range(5) if len(old[a])<=1}
        def take(a,n,skip=0):
            r=[shift(q,q[0]) for q in get(a)[skip:]]
            for v in old[a]:r+=get(v,a)
            assert len(r)>=n
            return r[:n]
        if len(ends)==2:
            b,=N[5]&ends;c,=ends-{b}
            if i==5:R=take(b,4)+[get(c)[0],(44,),(45,)]
            else:R=[shift(get(c)[0],53),*take(c,3,1),get(b)[0],shift((44,),54),shift((45,),55)]
        elif len(ends)==3:
            z,=[a for a in ends if not old[a]]
            t,=N[i]-{z}
            R=[shift(sole(z,t),54+i),*take(z,3),*take(t,3)]
        else:
            m,=set(range(5))-ends
            c,=N[i]&old[m];e,=old[m]-{c}
            a,=N[i]-{c};b,=old[a]
            extra=sole(a) if get(a) else sole(a,m)+sole(a,e)
            both=get(b,a)
            R=[shift(sole(a,c),54+i),shift(extra,57+i),
               *(both[:2] if a<b else both[2:]),*take(c,3)]
    assert len(R)==7
    return tuple(R)

def deal(p):
    graph=edges(p)
    return [give(t,frozenset(e for e in graph if e[1]<=t)) for t in range(7)]

def coeff(row):
    r=[0]*53
    for x in row:
        sign=1 if x>0 else -1
        t=abs(x)
        if t<100:r[t]+=sign
        else:
            for j in range(4):r[j]+=sign*(t-100)**j
    return [c%67 for c in r]

def free(rows):
    # Independent evaluation variables. Eliminate random pads first.
    piv={}
    for row in rows:
        v={abs(k):1 if k>0 else -1 for k in row}
        assert len(v)==len(row)
        while v:
            t=min(v)
            if t in piv:
                f=v[t]
                for k,a in piv[t].items():
                    b=(v.get(k,0)-a*f)%67
                    if b:v[k]=b
                    elif k in v:del v[k]
            else:
                f=pow(v[t],-1,67)
                piv[t]={k:a*f%67 for k,a in v.items()}
                break
    return [r for k,r in piv.items() if k>=100]

def audit():
    count=Counter()
    histories={}
    for p in paths():
        X=deal(p)
        for i,share in enumerate(X):
            assert histories.setdefault(key(p,i),share)==share
        for m in range(128):
            s={v for v in range(7) if m>>v&1}
            authorized=any(p[j] in s and p[j-1] in s for j in range(7))
            if authorized and len(s)>2:continue
            r=free([row for v in sorted(s) for row in X[v]])
            if authorized:
                assert len(r)==4 and all(len(x)==1 for x in r),(p,s,r)
                assert len({next(iter(x))%67 for x in r})==4
                count['edge']+=1
            else:
                assert not r,(p,s,r)
                count['private']+=1
    assert count=={'edge':5040,'private':20880} and len(histories)==913
    print(count,'prefixes',len(histories),'free evaluation checks passed')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not optimize')
    audit()
