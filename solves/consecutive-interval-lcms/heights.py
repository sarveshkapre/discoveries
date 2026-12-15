"""Exact search at lengths five and six. Only the Python standard library."""
from math import gcd, isqrt, lcm, prod
from fractions import Fraction as F


def check(ok):
    if not ok:
        raise ArithmeticError('arithmetic check failed')


def values(n,k):
    row=range(n+1,n+k+1)
    return prod(row),lcm(*row)


def ratios(k):
    # A factor p occurs once for every multiple of p^j after the first.
    period=lcm(*range(1,k))
    v=set()
    for n in range(period):
        product,divisor=values(n,k)
        check(product%divisor==0)
        v.add(product//divisor)
    return sorted({F(b,a) for a in v for b in v if b>a})


def bracket(a,b,k,Q):
    D=100*Q*Q
    goal=b*D**k
    # Newton's method from a strict upper bound. Certify both endpoints.
    A=2*D
    while True:
        r=((k-1)*A+goal//(a*A**(k-1)))//k
        if r>=A:
            break
        A=r
    check(a*A**k<goal<a*(A+1)**k and D//gcd(A,D)>Q)
    return A,D


def ceildiv(x,y):
    return -((-x)//y)


def slopes(A,D,Q,K):
    """All reduced 1<p/q<2 with q<=Q and |A/D-p/q|<K/q^2."""
    num,den=A,D
    # Columns are consecutive convergents (u,v) and (x,w).
    x,w,u,v=0,1,1,0
    while den:
        part,rem=divmod(num,den)
        num,den=den,rem
        x,w,u,v=u,v,x+part*u,w+part*v
        if v>Q:
            return
        check(den and abs(u*w-x*v)==1)
        next_v=(num//den)*v+w
        high=min(Q,next_v-1)
        if v>high:
            continue
        err0=A*v-D*u
        err1=A*w-D*x
        check(abs(err0)*next_v<=D)
        if v<u<2*v and abs(err0)*v<K*D:
            yield u,v
        # s is the determinant with the current convergent, up to sign.
        for j in range(1,K+1):
            if j==1:
                bands=[(v,min(high,2*K*v)),(max((2*K)*v+1,next_v-2*K*v),high)]
            else:
                bands=[(v,min(high,K*v//(j-1)))]
            for s in (j,-j):
                for lo,hi in bands:
                    if lo>hi:
                        continue
                    for r in range(ceildiv(lo-s*w,v),(hi-s*w)//v+1):
                        if gcd(r,s)!=1:
                            continue
                        q=r*v+s*w
                        # In coordinates the linear form has small entries.
                        if abs(r*err0+s*err1)*q>=K*D:
                            continue
                        p=r*u+s*x
                        if q<p<2*q:
                            yield p,q
    raise ArithmeticError('precision exhausted')


def scales5(a,b,p,q):
    # For z=g^2 solve A*z^2+B*z+C=0 over the integers.
    A=a*p**5-b*q**5
    B=-5*(a*p**3-b*q**3)
    C=4*(a*p-b*q)
    check(A!=0)
    disc=B*B-4*A*C
    if disc<0:
        return
    h=isqrt(disc)
    if h*h!=disc:
        return
    for t in sorted({h,-h}):
        z,rem=divmod(t-B,2*A)
        if not rem and z>0 and isqrt(z)**2==z:
            yield isqrt(z)


def scales6(a,b):
    return [g for g in range(1,isqrt(225*(b-a))+1,2) if 225*(b-a)%(g*g)==0]


def roots(k,a,b,Q):
    K={5:3,6:11}[k]
    A,D=bracket(a,b,k,Q)
    start=3 if k==5 else 7
    def evaluate(X,Y):
        if not start<=X<=Q or not X<Y<2*X:
            return
        if k==6 and (not X%2 or not Y%2):
            return
        step=k-4
        n,m=(X-start)//step,(Y-start)//step
        L,T=values(n,k)
        R,U=values(m,k)
        if a*R==b*L:
            found.add((n,m,T==U,m>=n+k))
    found=set()
    for X in range(start,min(20,Q+1)):
        for Y in range(X+1,2*X):
            evaluate(X,Y)
    count=0
    allowed=scales6(a,b) if k==6 else ()
    for p,q in slopes(A,D,Q,K):
        count+=1
        if k==6 and (not p%2 or not q%2):
            continue
        for g in (scales5(a,b,p,q) if k==5 else allowed):
            if g*q>=20:
                evaluate(g*q,g*p)
    return count,sorted(found)


def run(Q):
    for k in [5,6]:
        T={5:5,6:35}[k]
        bound={5:F(5,3),6:F(3,2)}[k]
        check(bound*T/(1+(k-1)*(1-F(T,400))) < {5:2,6:10}[k])
        for ratio in ratios(k):
            a,b=ratio.denominator,ratio.numerator
            check(ratio<bound**k)
            count,hits=roots(k,a,b,Q)
            print(k,a,b,count,hits,flush=True)
            check(not any(hit and disjoint for _,_,hit,disjoint in hits))


if __name__=='__main__':
    run(10**1000)
