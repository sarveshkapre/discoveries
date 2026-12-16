"""Independent integer checks from products, the original recurrence and box slices."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb

def add(f,g):
    h=[0]*max(len(f),len(g))
    for a in (f,g):
        for i,t in enumerate(a):
            h[i]+=t
    return h

def mul(f,r):
    a=[0]*(len(f)+r-1)
    c=0
    for i in range(len(a)):
        if i<len(f):
            c+=f[i]
        if i>=r:
            c-=f[i-r]
        a[i]=c
    return a

def box(c):
    a=[1]
    for r in c:
        a=mul(a,r)
    return a

def minors(a):
    return [v*v-a[i-1]*a[i+1] for i,v in enumerate(a) if 0<i<len(a)-1]

@lru_cache(None)
def original(parts):
    if not parts:
        return [1]
    a=[]
    for x in sorted(set(parts)):
        shift=sum(max(0,j-x) for j in parts)
        i=parts.index(x)
        b=original(parts[:i]+parts[i+1:])
        for r in range(1,x):
            b=mul(b,sum(parts)-r)
        a=add(a,[0]*shift+b)
    return a

def test_pairs():
    cases=0
    for b in range(1,81):
        for a in range(1,b+1):
            if a==b:
                g=box(r for r in range(1,2*b) if r!=b)
            elif a==1:
                g=mul([2]+[1]*(b-1),b-1)
            elif (a,b)==(2,3):
                g=mul([2,2,1],4)
            else:
                u=b-1 if b-a>1 else b+1
                v=b+1 if u<b else b+2
                assert len({a,b,u,v})==4 and max(u,v)<a+b
                g=mul(mul([2]*a+[1]*(b-a),u),v)
                for k in range(u+v-1,len(g)):
                    x=u+v+b-2-k
                    y=max(0,x-b+a)
                    assert 2*g[k]==x*(x+1)+y*(y+1)
            assert all(x>=0 for x in minors(g))
            if b<=20:
                h=box(r for r in range(1,a+b) if r not in (a,b))
                if a!=b:
                    h=add(mul(h,a),mul(h,b))
                assert h==original((a,b))[::-1]
            cases+=1
    print('Two parts, all pairs through 80, original recurrence through 20:',cases)

def T(d,z):
    return sum(comb(z-d*t+2,2) for t in range(z//d+1))

def test_four():
    f=[]
    for m in range(101):
        f=add(f,box([m+1,m+2,m+3]))
        assert f==original((1,)*m+(4,))[::-1]
        assert min(minors(f))>0
        if m==0:
            continue
        for k in range(m+2):
            assert f[k]==((m+1)*comb(k+2,2)-sum(T(1,k-h)for h in (1,2,3))
                          +sum(T(2,k-h)for h in (3,4,5))-T(3,k-6))
        for j in range((3*m+4)//2+1):
            assert f[-1-j]==T(3,j)-sum(T(2,j-m-h)for h in (1,2,3))
        for k in range(m+2,(3*m+5)//2+1):
            assert f[k]-2*f[k-1]+f[k-2] <= (m+1)-(3*m+2)+sum(
                (k-h)//2+1 for h in (3,4,5))-(k//3-1)<0
    print('One four and zero through 100 singletons: 101 cases')

def test_growth():
    comparisons=0
    for d in range(2,6):
        for c in combinations_with_replacement(range(1,7),d):
            f=box(c)
            for m in range(1,9):
                g=add(f,box([x+m for x in c]))
                padded=f+[0]*(len(g)-len(f)+1)
                shifted=g+[0]
                for i in range(1,len(g)):
                    for j in range((d-1)*i,len(g)):
                        x,y=padded,shifted
                        assert y[i]*y[j]-y[i-1]*y[j+1]>=x[i]*x[j]-x[i-1]*x[j+1]
                        comparisons+=1
                f=g
    print('Separated minor increments:',comparisons)

def test_fibers():
    fibers=0
    for d in range(1,5):
        for pairs in combinations_with_replacement(product(range(6),range(4)),d):
            K=sum(r for r,_ in pairs)
            s=max(r for r,_ in pairs)
            p=box(r+1 for r,_ in pairs)
            for v in range(1,9):
                sides=[r+1-max(0,v-D) for r,D in pairs]
                if min(sides)>0:
                    f=box(sides)
                    p=add(p,add(f,[0]*(K+1-len(f))+f))
                assert p==p[::-1]
                assert all(p[i]>=p[i-1] for i in range(1,min(K//2,s)+1))
                assert all(p[i]>=p[i-1] for i in range(1,K//2+1))
                fibers+=1
    print('Weighted fibers including all central differences in this finite grid:',fibers)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    test_pairs()
    test_four()
    test_growth()
    test_fibers()
