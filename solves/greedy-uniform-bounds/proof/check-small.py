"""Eventual fifth digits for 2 <= g <= 8. All arithmetic is exact.
A Lin(a,b) denotes a*n+b on the full tail of positive integers n.
"""
from itertools import product
from math import gcd

if not __debug__:raise RuntimeError('Assertions required.')

class Lin(tuple):
    # Ordered by slope first. Operations on these pairs are exact for
    # every sufficiently large n in the current progression.
    def __new__(cls,a,b):
        return tuple.__new__(cls,(a,b))
    def __lt__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__lt__(x,y)
    def __le__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__le__(x,y)
    def __gt__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__gt__(x,y)
    def __ge__(x,y):
        if isinstance(y,int):y=(0,y)
        return tuple.__ge__(x,y)
    def __add__(x,y):
        if isinstance(y,int):return Lin(x[0],x[1]+y)
        return Lin(x[0]+y[0],x[1]+y[1])
    __radd__=__add__
    def __neg__(x):return Lin(-x[0],-x[1])
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,c):
        assert isinstance(c,int)
        return Lin(x[0]*c,x[1]*c)
    __rmul__=__mul__
    def __abs__(x):return -x if x<0 else x
    def __floordiv__(x,y):
        if isinstance(y,int):
            if x[0]%y:raise Split(abs(y)//gcd(y,x[0]))
            return Lin(x[0]//y,x[1]//y)
        assert y[0]>0
        n,r=divmod(x[0],y[0])
        return n-int(not r and x[1]<n*y[1])
    def __mod__(x,y):return x-(x//y)*y
    def __divmod__(x,y):return x//y,x%y
def lin(x):return Lin(0,x) if isinstance(x,int) else x
class Split(Exception):pass
def prefix(g,m,a):
    h=g*m-a
    Q=(h+1)//2
    A=max(Lin(0,1),(g+1)//2*m-Q)
    B=h-g-a+2
    D=h//2-g+1
    return h,(m,-1,0,0),(a,B,-1,0),(A,D,Q,-1)

def fail(g,m,a,V):
    # If the new term fails, return g+1 distinct (s,i,j,k) witnessing it.
    # Cancel common old counts. Reduce the origin's first count modulo m
    # with a carry to the second count. The original rows stay available.
    h,K2,K3,K4=prefix(g,m,a)
    # Working with h/3<T, so b<=2. A point in the layer with most X
    # is the translate origin. Find a column minimum successively.
    c,P,R,T=V
    assert 3*T>h
    A,D,Q,_=K4
    B=K3[1]
    # Safe eventual bounds from the last non-negligible coordinates.
    for b in (1,2):
        if b*T>h:break
        typ=[]
        for s,k in product(range(b+1),range(-5,6)):
            w=s*T-k
            if not -h<=w<=h:continue
            for j in range(-6,7):
                z=s*R+k*Q-j
                y=s*P+k*D+j*B
                if abs(z)>h or abs(y)>h+2*g+10:continue
                x=s*c+j*a+k*A
                typ.append((s,j,k,w,z,y,x))
        for t in sorted({-u[3] for u in typ if u[3]<=0}):
            W=[u for u in typ if 0<=u[3]+t<=h]
            if max(u[0] for u in W)<b:continue
            for z in sorted({-u[4] for u in W if u[4]<=0}):
                WZ=[u for u in W if 0<=u[4]+z<=h-u[3]-t]
                if not WZ or max(u[0] for u in WZ)<b:continue
                for x in sorted({-u[6]%m for u in WZ}):
                    if t+z+x+b>h:continue
                    opt=[]
                    for s,j,k,w,v,l,c0 in WZ:
                        d=h-(b-s)-(w+t)-(v+z)
                        q,x0=divmod(c0+x,m)
                        for n in range(lin(d-x0)//m+1):
                            y=l+q-n
                            lo=max(0,-y)
                            hi=min(h-b-x-z-t,d-x0-n*m-y)
                            if lo<=hi:
                                opt.append((lo,hi,(s,n-q,j,k)))
                    if len(opt)<=g:continue
                    # The largest overlap of intervals occurs at a left end.
                    for y in sorted({l for l,u,row in opt}):
                        good=[r for l,u,r in opt if l<=y<=u]
                        if len(good)>g and min(r[0] for r in good)==0 and max(r[0] for r in good)==b:
                            keep=[min(good),max(good)]
                            for r in good:
                                if r not in keep and len(keep)<=g:keep.append(r)
                            return tuple(keep)
    return None

def guard(g,m,a,S,T):
    # A legal row must satisfy at least one of these inequalities.
    # For a fixed s retain just the largest row sum and smallest entries.
    h,*K=prefix(g,m,a)
    b=max(s[0] for s in S)
    assert len(S)==g+1 and len(set(S))==g+1
    last={}
    mins=[{} for _ in range(4)]
    for s,i,j,k in S:
        off=[i*x+j*y+k*z for x,y,z in zip(*K)]
        last[s]=max(last.get(s,sum(off)+b-s),sum(off)+b-s)
        for t,v in enumerate(off):
            mins[t][s]=min(mins[t].get(s,v),v)
    for s,c in last.items():
        for w in product(*(d.items() for d in mins)):
            yield tuple(u-s for u,z in w)[:3]+(h+1+sum(z for u,z in w)-c+(w[3][0]-s)*T,)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))
def mul(n,x):
    return tuple(n*t for t in x)
def value(r,v):
    return r[-1]+sum(a*b for a,b in zip(r,v))

def normalize(rows):
    kept={}
    for r in rows:
        k=gcd(*r[:3])
        if not k:
            if r[-1]>0:return None
            continue
        k=gcd(k,r[-1][0])
        d=tuple(t//k for t in r[:3])
        c=-(-r[-1]//k)
        if d not in kept or c>kept[d]:kept[d]=c
    return [d+(v,) for d,v in kept.items()]

def minimum(rows):
    # Project away c before P, round bounds on integer linear forms, then
    # back-substitute. Return the first prefix that fails to lift, if any.
    ys=normalize(rows)
    back=[]
    for a in range(3):
        if ys is None:return
        plus=[r for r in ys if r[a]>0]
        minus=[r for r in ys if r[a]<0]
        back.append((a,plus,minus))
        ys=normalize([r for r in ys if not r[a]]+
                     [add(mul(p[a],q),mul(-q[a],p)) for p in plus for q in minus])
    if ys is None:return
    v=[Lin(0,0)]*3
    for a,P,N in reversed(back):
        lo=max(-(value(r,v)//r[a]) for r in N)
        hi=min(-value(r,v)//r[a] for r in P)
        if lo>hi:
            return tuple(v),a
        v[a]=lo
    assert all(value(r,v)<=0 for r in rows)
    return tuple(v),-1

def box(g,m,a):
    h,K2,K3,K4=prefix(g,m,a)
    Q=K4[2]
    lo=(Lin(0,0),)*3
    hi=(m-1,K3[1]-1,Q-1)
    return [tuple((i==j)*s for j in range(3))+(-s*z[i],)
            for i in range(3) for s,z in ((1,hi),(-1,lo))]

def solve(g,m,a,T):
    safe=box(g,m,a)
    best=None
    known=[]
    memo={}
    steps=0
    def visit(A):
        nonlocal best,steps
        steps+=1
        if steps>20000:raise RuntimeError((g,m,a,best))
        u=minimum(A)
        if u is None:return
        v,miss=u
        if best and best[::-1]<=v[::-1]:return
        if miss>=0:
            # With the selected upper digits fixed, no integer can fill
            # this slot. Branch over increases of those upper digits.
            assert miss<2
            for j in range(miss+1,3):
                visit(A+[tuple(-(k==j) for k in range(3))+(v[j]+1,)])
                A=A+[tuple(int(k==j) for k in range(3))+(-v[j],)]
            return
        if v not in memo:
            for alts in known:
                if all(value(r,v)>0 for r in alts):
                    memo[v]=alts
                    break
            else:
                S=fail(g,m,a,v+(T,))
                if S is None:
                    memo[v]=None
                else:
                    rows=list(guard(g,m,a,S,T))
                    assert all(value(r,v)>0 for r in rows),(g,m,a,v,S)
                    D={}
                    for r in rows:
                        u=gcd(*r[:-1])
                        if not u:continue
                        u=gcd(u,r[-1][0])
                        d=tuple(t//u for t in r[:-1])
                        c=-(-r[-1]//u)
                        D[d]=min(c,D.get(d,c))
                    alts=[d+(c,) for d,c in D.items()]
                    known.append(alts)
                    memo[v]=alts
        if memo[v] is None:
            best=v
            return
        # Partition the union by the first satisfied alternative.
        options=[]
        for r in memo[v]:
            B=A+[r]
            q=minimum(B)
            if q is not None: options.append((q[0][::-1],B))
            A=A+[add(mul(-1,r),(0,0,0,Lin(0,1)))]
        for t,B in sorted(options):
            if best is None or t<best[::-1]:visit(B)
    visit(safe)
    return best,steps,len(known)

def expect(g,a,m,V):
    c,P,R,T=V
    d=m[0]
    # Slopes are in units of m/2. The first entry is taken modulo 2.
    if g==2:
        triple=(1,3 if a==1 else 1,1)
    elif g==3 or a>3 or (g%2 and (m[1]%2 or a!=1)):
        i=2*(g//3)+int(g%6==5)
        triple=(0,i,g-i)
    elif g%2:
        j=2*((g+1)//4)+1
        triple=(1,g+j,j)
    else:
        triple=((-g//2)%2,3*g//2,g//2)
    assert (2*c[0]% (2*d),2*P[0],2*R[0])==tuple(d*x for x in triple)
    h,K2,K3,K4=prefix(g,m,a)
    assert 2*T[0]==g*d
    # Exact fifth row needed at either of the two boundary configurations.
    if (g,a)==(4,4):
        assert V==(Lin(0,1),m-2,m-1,2*m-4)
        x=K3+(0,)
        y=K4+(0,)
        z=V+(-1,)
        offsets=[(0,)*5,add(y,mul(-1,x)),add(z,mul(-1,y)),add(z,mul(-1,x))]
        assert -sum(map(min,zip(*offsets)))==h
    if (g,a)==(7,1) and m[1]%2==0:
        assert V==(m//2+1,6*m-12,5*m//2,7*m//2-1)
        assert 2*T+2>h

def proof(g,a,m):
    assert m[0]<=64,(g,a,m)
    T0=g*m-a-g*m//2
    count=0
    try:
        for T in (T0,T0+1):
            v,n,_=solve(g,m,a,T)
            count+=n
            if v:
                expect(g,a,m,v+(T,))
                # The preceding integer in the same digit box must fail.
                c,P,R=v
                assert c>0 and fail(g,m,a,(c-1,P,R,T)) is not None
                return 1,count
        raise AssertionError((g,m,a))
    except Split as s:
        d=s.args[0]
        assert d>1
        u=[proof(g,a,Lin(m[0]*d,m[1]+m[0]*i)) for i in range(d)]
        return tuple(map(sum,zip(*u)))

def main():
    totals=[]
    for g in range(2,9):
        checks=[proof(g,a,Lin(2,mu)) for a in range(1,g+1) for mu in (0,1)]
        totals.extend(checks)
        print('g',g,'progressions',sum(i for i,j in checks),flush=True)
    n,w=map(sum,zip(*totals))
    print(n,'progressions,',w,'nodes,',n,'preceding trials rejected.')

if __name__=='__main__':main()
