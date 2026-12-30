"""Independent numerical checks of the expansion and the two transition terms.

Run via python3 -B checks/quet_waves.py. Arithmetic for a(n) is integral.
The other columns are high-precision approximations, not interval enclosures.
"""
from bisect import bisect_right
from decimal import Decimal as D, localcontext
from functools import lru_cache
from jumps import direct, value

prefix=direct(100000)
one=D(1)
two=D(2)


def start(n):
    return (((one+18*n).sqrt()-1)/6)**2


def z(x):
    return 2*x+two*x.sqrt()/3


def locate(y,pred=None):
    if y<prefix[-1]:
        p=bisect_right(prefix,y)-1
        assert 1<=p and prefix[p]<=y<prefix[p+1]
        return p,prefix[p],prefix[p+1]-prefix[p]
    p,b,d,_=pred
    # The clock may have crossed a block boundary. Certify the bracket.
    while y<b:
        p-=1
        lo=value(p)
        b,d=lo,b-lo
    while y>=b+d:
        p+=1
        b+=d
        d=value(p+1)-b
    assert b<=y<b+d
    return p,b,d


def phase(u):
    return u*(u-1)


def carrier(y,pred=None):
    _,b,d=locate(y,pred)
    return phase((y-b)/d)+one/9


def pieces(x):
    """Intervals in v=sqrt(t). On each interval G(t) is a quartic in v."""
    lo=one
    hi=x.sqrt()
    p=bisect_right(prefix,z(one))-1
    while lo<hi:
        q=min(hi,((one+18*prefix[p+1]).sqrt()-1)/6)
        d=prefix[p+1]-prefix[p]
        a,b,c=-D(prefix[p])/d,two/(3*d),two/d
        yield lo,q,{0:a*a-a+one/9,1:(2*a-1)*b,
                    2:b*b+(2*a-1)*c,3:2*b*c,4:c*c}
        lo=q
        p+=1


def evaluate(poly,v):
    return sum(c*v**r for r,c in poly.items())


def cascade(k,x):
    """Apply each B from low order to high. Carry integrals across cuts."""
    if x==1:
        return carrier(z(x))
    boundary=[D(0)]*k
    for lo,hi,w in pieces(x):
        for i in range(k):
            order=2**(i+2)   # 2a, after substituting t=v^2
            mean={r:c*order/(order+r) for r,c in w.items()}
            assert -order not in mean
            mean[-order]=(boundary[i]-evaluate(mean,lo))*lo**order
            boundary[i]=evaluate(mean,hi)
            for r,c in mean.items():
                w[r]=w.get(r,0)-c
    return evaluate(w,hi)


def partial_fractions(k,x):
    """Use a single linear combination of means of the original G.

    Integrate in t, expressing each term as a power of t/x.
    """
    orders=[2**i for i in range(1,k+1)]
    means={a:D(0) for a in orders}
    for lo,hi,w in pieces(x):
        for a in orders:
            l=(lo*lo/x)**a
            h=(hi*hi/x)**a
            means[a]+=sum(c*a*(h*hi**r-l*lo**r)/(D(a)+D(r)/2)
                          for r,c in w.items())
    answer=carrier(z(x))
    for a in orders:
        weight=-one
        for b in orders:
            if a!=b:
                weight*=D(a)/(a-b)
        answer+=weight*means[a]
    return answer


def errors(n,a,count=36):
    """Normalized residuals after 0,1,...,count terms."""
    out=[D(n)/2-D(a)/n]
    factor=D(n).sqrt()
    b=two.sqrt()/3
    rho=two.sqrt()
    s=one/2
    for i in range(count):
        out.append(out[-1]-b*factor)
        rho=rho.sqrt()
        b*=((one/(2+s))-one/2)*2*rho
        s/=2
        factor=factor.sqrt()
    assert abs(b*factor)<D('1e-150')
    return out


def compare(k,x):
    a=cascade(k,x)
    b=partial_fractions(k,x)
    assert abs(a-b)<D('1e-80'),(k,x,a,b)
    return a


def correction(n,h):
    x=[start(n)]
    assert abs(z(x[0])-n)<D('1e-70')
    while x[-1].sqrt()>2**(len(x)-1):
        x.append(x[-1].sqrt())
    m=len(x)-1
    assert m>=2 and 2**(m-1)<x[-1]<=4**m
    r=m-1
    terms=[]
    for i,t in enumerate(x):
        y=D(n) if i==0 else z(t)
        pred=h[-i-1] if i<len(h) else None
        p,b,d=locate(y,pred)
        assert (p+1)**2<=16*n
        assert 2*d>p and d<=p and b<=y<b+d
        g=carrier(y,pred)
        assert -one/4<=g-one/9<=D('1e-100')
        if i<r:
            terms.append((-1)**i*(g+one/18))
        else:
            terms.append((-1)**i*compare(i,t))
    return m,sum(terms)-one/18


def row(n,a,h,digits):
    with localcontext() as ctx:
        ctx.prec=digits
        e=errors(n,a)
        root=D(n).sqrt()
        ratios=[]
        for i in range(4):
            ratios.append(e[i]/root)
            root=root.sqrt()
        m,omega=correction(n,h)
        return m,*ratios,e[-1],omega,e[-1]-omega

def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    with localcontext() as ctx:
        ctx.prec=190
        for y in [D(1),D('1.0001'),start(4),start(6),D('3.125'),
                  start(78),start(92),D('105.314159')]:
            for k in range(8):
                compare(k,y)
        print('Two integrations at transition points, endpoints and interiors agree.')
        print('log10(n), m, first four coefficient ratios, e, Omega, e-Omega')
        for p in [6,12,18,24,30,36,45,60,70,85,100]:
            n=10**p
            a,h=value(n,trace=True)
            row1=row(n,a,h,190)
            row2=row(n,a,h,230)
            assert row1[0]==row2[0]
            assert all(abs(u-v)<D('1e-80') for u,v in zip(row1[1:],row2[1:]))
            print(p,row1[0],*(format(v,'.12f') for v in row1[1:]))
        print('log10(parent), e(left), e(mid), difference')
        for p in [4,12,20,30,45]:
            parent=10**p
            n=value(parent)
            a=value(n)
            b=value(n+parent//2)
            assert b==a+n*(parent//2)
            u=errors(n,a)[-1]
            v=errors(n+parent//2,b)[-1]
            print(p,*(format(z,'.15f') for z in (u,v,u-v)))
    print('PASS')


if __name__=='__main__':
    main()
