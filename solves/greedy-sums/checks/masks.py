"""Boundedness of deviations for nonnegative greedy sums with weight S >= 3.
Certificate routines with only Python standard library dependencies.
Words are tuples of forward differences of the skipped-count function H.
"""
from fractions import Fraction
from collections import deque

def literal(pos,N):
    a=[0]; x=0; holes=set()
    b=max(pos)
    while len(a)<=N:
        x+=1
        if x in holes:continue
        a.append(x)
        j=len(a)-1-b
        if j>=1:holes.add(sum(a[j+i] for i in pos))
    h=[v-i for i,v in enumerate(a)]
    return a, h

def trans(pos,w):
    s=len(pos); p=sum(pos); b=max(pos); r=len(w)
    assert s>=3 and r>=max(1,2*b)
    lengths=[s-1+sum(w[k+i] for i in pos) for k in range(r-b)]
    pool=[]
    for d in lengths: pool.extend([0]*(d-1)+[1])
    pool.append(0)  # the next gap has length >=2
    assert len(pool)>=r+lengths[0]-1
    for t in range(lengths[0]):
        v=tuple(pool[t:t+r])
        e=p-1-t+sum(sum(v[:i]) for i in pos)
        yield v,e

def graph(pos,limit=50000):
    s=len(pos); p=sum(pos); b=max(pos); r=max(1,2*b)
    m=s-1+p
    a,h=literal(pos,m+r+2)
    starts={n:(tuple(h[j+1]-h[j] for j in range(n,n+r)),
               p+sum(h[n+i] for i in pos)-n) for n in range(1,m+1)}
    q=deque(w for w,_ in starts.values()); g={}
    while q:
        w=q.popleft()
        if w in g:continue
        if len(g)>=limit:raise ValueError('size limit, no conclusion')
        g[w]=list(trans(pos,w))
        q.extend(v for v,e in g[w] if v not in g)
    return starts,g

def validate(pos,N=20000):
    starts,g=graph(pos)
    r=len(next(iter(g)))
    s=len(pos);a,h=literal(pos,N+2*r+2*s)
    delta=lambda n:sum(a[n+i] for i in pos)-(s+1)*n
    state=lambda n:tuple(h[j+1]-h[j] for j in range(n,n+r))
    assert all(t==(state(n),delta(n)) for n,t in starts.items())
    k=len(starts)
    for n in range(1,N):
        if k>=N:return
        assert k==s*n+delta(n)
        for v,e in g[state(n)]:
            k+=1
            assert v==state(k) and e-delta(n)==delta(k)
    raise AssertionError('incomplete scan')

def analyze(pos):
    starts,g=graph(pos)
    roots=[(w,e) for w in g for e in (1,-1)]
    dist={v:0 for v in roots}; pred={}; size=2*len(g)
    # Bellman-Ford on the parity lift, with value sign*D.
    for _ in range(size):
        last=None
        for (w,sgn),z in list(dist.items()):
            for t,(v,e) in enumerate(g[w]):
                u=(v,-sgn)
                if u not in dist or dist[u]<z-sgn*e:
                    dist[u]=z-sgn*e
                    pred[u]=((w,sgn),t)
                    last=u
        if last is None:break
    # All words are reachable. Starting with either sign also detects
    # cycles with negative drift. Absolute weight ignores the initial sign.
    if last is not None:
        for _ in range(size):last=pred[last][0]
        path=[];u=last
        while True:
            u,t=pred[u];path.append((u[0],t))
            if u==last:break
        path.reverse()
        drift=0
        for w,t in path:drift=g[w][t][1]-drift
        assert drift and len(path)%2==0
        return len(g),drift,path
    lo={};hi={}
    for w,z in starts.values():
        lo[w]=min(lo.get(w,z),z);hi[w]=max(hi.get(w,z),z)
    for _ in range(size+1):
        done=True
        for w in list(lo):
            for v,e in g[w]:
                l,u=e-hi[w],e-lo[w]
                if v not in lo or l<lo[v] or u>hi[v]:
                    done=False;lo[v]=min(lo.get(v,l),l);hi[v]=max(hi.get(v,u),u)
        if done:break
    assert done
    return len(g),0,(min(lo.values()),max(hi.values()))

def word(w):return ''.join(map(str,w))
if __name__=='__main__':
    for pos in [(0,1,3),(0,2,3),(0,1,4),(0,3,6),(0,9,18),(0,1,5),(0,2,7),(0,0,0),(0,0,5),(0,1,1,4),(0,1,3,4)]:
        validate(pos)
        z,d,t=analyze(pos)
        print(pos,z,d,[(word(w),i) for w,i in t] if d else t,flush=True)

def sharp(pos):
    roots,g=graph(pos)
    y={(w,e):0 for w in g for e in [1,-1]}
    for _ in range(len(y)+1):
        old=y.copy()
        for (w,sgn),val in old.items():
            for v,e in g[w]:
                key=(v,-sgn)
                y[key]=max(y[key],val-4*sgn*e-1)
        if y==old:break
    for w in g:
        for v,e in g[w]:
            for sgn in [1,-1]:
                assert y[v,-sgn]>=y[w,sgn]-4*sgn*e-1
    print('potential',[(word(w),y[w,1],y[w,-1]) for w in sorted(g)])
    return y

def coefficient(pos,cap=300):
    """Maximum absolute cycle mean. The cap only limits this implementation."""
    _,g=graph(pos,cap)
    index={w:i for i,w in enumerate(g)}
    V=2*len(g)
    edges=[(2*index[w]+b,2*index[v]+1-b,e if b else -e)
           for w in g for v,e in g[w] for b in range(2)]
    def above(q):
        # A positive cycle after subtracting the trial mean exists
        # iff relaxation improves in round V from zero at every vertex.
        d=[0]*V
        trial=[(x,y,q.denominator*w-q.numerator) for x,y,w in edges]
        for _ in range(V):
            r=d.copy()
            for x,y,z in trial:
                if r[y]<d[x]+z:r[y]=d[x]+z
            if d==r:return False
            d=r
        return True
    if not above(Fraction(0)):return Fraction(0)
    lo=Fraction(0);hi=Fraction(max(w for _,_,w in edges))
    # The distinct reduced fractions have distance at least 1/V².
    while (hi-lo)*(V**2)>=1:
        mid=(lo+hi)/2
        if above(mid):lo=mid
        else:hi=mid
    a=((lo+hi)/2).limit_denominator(V)
    assert lo<a<=hi and not above(a)
    return a

if __name__=='__main__':
    sharp((0,1,3))
    assert coefficient((0,1,3))==Fraction(1,4)
    assert coefficient((0,3,6))==0
    assert analyze((0,3,6))[2]==(3,8)
    print('Exact cycle means for (0,1,3) and (0,3,6): 1/4, 0')
