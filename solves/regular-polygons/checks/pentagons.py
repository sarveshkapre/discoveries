"""Support angles. An index a means a*pi/(5n), 0<a<5n.
All trigonometric equations use exact integral cyclotomic remainders.
"""
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import product
from math import gcd
def div(a,b):
    q=[0]*(len(a)-len(b)+1)
    for i in reversed(range(len(q))):
        t=q[i]=a[i+len(b)-1]
        for j,y in enumerate(b):
            a[i+j]-=y*t
    assert not any(a)
    return q
@lru_cache(None)
def phi(m):
    f=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0: f=div(f,phi(d))
    return f
def powers(m):
    f=phi(m)
    v=(1,)+(0,)*(len(f)-2)
    out=[]
    for _ in range(m):
        out.append(v)
        v=tuple(a-b*v[-1] for a,b in zip((0,)+v[:-1],f))
    assert v==out[0]
    return out
def rotations(t):
    return [t[i:]+t[:i] for i in range(5)]
def signed(t,n):
    return tuple(5*n-x for x in t)
def family(n):
    v=set()
    if n%2==0:
        for u in range(-n//2,n//2+1,2):
            t=(5*n//2,2*n-u,n-u,n+u,2*n+u)
            v.update(rotations(t))
    return v
def scan(n,step=1,verbose=True):
    m=10*n
    p=powers(m)
    def pair(i):return (p[i%m],p[-i%m])
    ks=range(step,5*n,step)
    def val(i):return tuple(a+b for a,b in zip(*pair(i)))
    H={i:val(i) for i in ks}
    J={i:tuple(sum(q) for q in zip(val(i),val(i+2*n),val(i-2*n))) for i in ks}
    # J(i) = (1+z^(2n)+z^(-2n)) H(i) = golden ratio times H(i).
    look={v:k for k,v in H.items()}
    assert len(look)==len(H)
    diffs=defaultdict(list)
    def sub(u,v):return tuple(a-b for a,b in zip(u,v))
    def ok(i,j):return (i-j)%2==0 and abs(i-j)<=2*n and 2*n<=i+j<=8*n
    for a,d in product(ks,repeat=2):
        if (a-d)%2==0:diffs[sub(H[d],H[a])].append((a,d))
    eq=set(); zero=set(); accepted=set()
    for b,c in product(ks,repeat=2):
        if not ok(b,c): continue
        for a,d in diffs.get(sub(J[c],J[b]),[]):
            if not ok(a,b) or not ok(c,d): continue
            e=look.get(tuple(x+y-z for x,y,z in zip(H[c],J[a],J[b])))
            if e is None or not ok(d,e) or not ok(e,a): continue
            t=(a,b,c,d,e)
            eq.add(t)
            # Check the defining Fourier relation independently.
            assert not any(map(sum,zip(*(p[(4*n*j+s*i)%m] for j,i in enumerate(t) for s in (1,-1)))))
            if not any(map(sum,zip(*(H[i] for i in t)))):
                zero.add(t);continue
            accepted.add(t)
    assert accepted=={signed(t,n) for t in accepted}
    # For a nonzero sum exactly one of a tuple and its negative has positive mean.
    f=family(n)
    assert not f.intersection({signed(t,n) for t in f})
    assert f.issubset(accepted)
    assert len(f)==(5*n//2 if n%2==0 else 0)
    noncentral={t for t in accepted if len(set(t))>1}
    extra=noncentral-f-{signed(t,n) for t in f}
    seen=set()
    if verbose:print(n,len(eq),len(zero),len(accepted)//2,len(noncentral)//2,len(extra)//2)
    for t in sorted(extra):
        if t in seen:continue
        orbit={q for v in (t,t[::-1],signed(t,n),signed(t[::-1],n)) for q in rotations(v)}
        assert orbit<=extra
        seen|=orbit
        g=gcd(n,*t)
        k=n//g
        tup=tuple(i//g for i in t)
        if len(set(i%2 for i in tup))>1:
            k*=2;tup=tuple(i*2 for i in tup)
        if verbose:print(k,tup,len(orbit)//2)
    table={(6,(4,12,22,22,12)), (6,(6,6,10,12,10)), (6,(6,6,16,22,16)),
           (6,(6,12,20,20,12)), (6,(9,13,19,19,13)),(12,(12,12,30,40,30)),
           (12,(12,20,30,30,20)),(12,(20,20,30,36,30)),(12,(20,24,30,30,24))}
    uniq=set()
    for den,t in table:
        if n%den:continue
        v=tuple(i*(n//den) for i in t)
        assert all(i%step==0 for i in v)
        orbit=set(rotations(v)+rotations(signed(v,n)))
        assert not (uniq&orbit) and len(orbit)==10
        uniq|=orbit
    assert uniq==extra
    central=sum(1 for i in ks if n<=i and 2*i<5*n)
    assert len(accepted-noncentral)==2*central
    assert len(accepted)==2*(central+len(f))+len(extra)
    return n*len(accepted)//2

def directly(n):
    # Generate the levels as endpoint pairs. Use a different Fourier test.
    m=10*n
    p=powers(m)
    def levels(axis):
        r={}
        for u in range(5*n):
            v=(axis-u)%(5*n)
            if u>=v:continue
            a=(2*u-axis)%m
            i=min(a,m-a)
            assert i not in r
            r[i]=(u,v)
        return r
    ans=0
    def add(u,v):return tuple(a+b for a,b in zip(u,v))
    def neg(u):return tuple(-a for a in u)
    for axis in (0,1):
        R=[levels((axis+2*j*n)%m) for j in range(5)]
        K=sorted(R[0])
        assert all(sorted(r)==K for r in R)
        if not K:continue
        def meet(i,j):
            # The chord endpoints interlace or coincide. Test the actual cyclic order.
            a,b=R[0][i]
            c,d=R[1][j]
            return a in (c,d) or b in (c,d) or ((a<c<b)!=(a<d<b))
        T={i:[j for j in K if meet(i,j)] for i in K}
        W=[{i:add(p[(4*j*n+i)%m],p[(4*j*n-i)%m]) for i in K} for j in range(5)]
        V={i:add(p[i],p[-i]) for i in K}
        left=defaultdict(list)
        for a in K:
            for b in T[a]:
                left[neg(add(W[0][a],W[1][b]))].append((a,b))
        for c in K:
            for d in T[c]:
                sm=add(W[2][c],W[3][d])
                for e in T[d]:
                    for a,b in left.get(add(sm,W[4][e]),[]):
                        if c in T[b] and a in T[e]:
                            if any(map(sum,zip(*(V[i] for i in (a,b,c,d,e))))):
                                ans+=1
    assert ans%2==0
    return n*(ans//2)

def prediction(n):
    if n%2: return n*(3*n+1)//2
    return 4*n*n+(45*n if n%12==0 else 25*n if n%6==0 else 0)
if __name__=='__main__':
    print('n feasible zeroRadius positive offCentre exceptional')
    assert scan(12,2)==12*(9+30+45)
    assert scan(84,2)==84*(63+210+45)
    for n in list(range(1,48))+[48,54,60,72,84]:
        v=scan(n,1,False)
        assert v==prediction(n)
        if n<=15 or n in [18,24]:assert directly(n)==v
        print('full',n,v)
    print('OK. Exact 60th- and 420th-root classifications and 52 full counts. 17 direct endpoint checks.')
