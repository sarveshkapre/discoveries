"""Checks of the moving cutoff and a finite approximation from n alone.

Predict first, using only indices i with i*i <= 16*n. The test later reads
the exact value of a_n from an independent run of the Lean executable.
The phase means are evaluated by elementary antiderivatives in sqrt(t).
Everything uses the Python standard library. Decimal values are diagnostic,
not certified intervals. Run in the package root with assertions enabled.
"""
from bisect import bisect_right
from decimal import Decimal as D, localcontext
from functools import lru_cache
from math import isqrt
from pathlib import Path

from jumps import direct, value

ONE, TWO = D(1), D(2)


def budget(n):
    assert n>=1
    target=(n-1).bit_length()  # least m with n <= 2**m
    j=0
    while (j*j << j)<target:
        j+=1
    return j


def coefficients():
    """Use the original coefficient equation, independent of the product."""
    c=TWO.sqrt()/3
    s=ONE/2
    b=TWO.sqrt()
    while True:
        yield c
        s/=2
        b=b.sqrt()
        c*=TWO*b*(ONE/(2+2*s)-ONE/2)


def moving_check():
    with localcontext() as ctx:
        ctx.prec=135
        cs=coefficients()
        c=[next(cs) for _ in range(110)]
        star=TWO/3
        for i in range(2,500):
            star/=ONE+TWO**(-i)
        assert str(star).startswith("0.4194224417951075977099561077")
        print("Product constant",format(star,'.24f'))
        print("h | budget at n_h | signed omitted series at n_h divided by n_h")
        for h in range(1,37):
            # At the boundary the first normalized power has this exact size.
            u=TWO**(h*(h+3)//2)
            d=(-1)**h*c[h]*u
            tail=D(0)
            for v in c[h:]:
                tail+=(-1)**h*v*u
                u=u.sqrt()
            # No construction of double-exponentially large integers.
            log2edge=h*(h+3) << h
            assert (h*h << h)<log2edge<=((h+1)**2 << (h+1))
            if h<11:
                assert budget(1<<log2edge)==h+1
                assert budget(1 << (h*h << h))==h
                assert budget((1 << (h*h << h))+1)==h+1
            assert abs(tail/d-1)<=TWO**(-h)
            assert abs(tail-star)<=2*TWO**(-h)
            if h in (1,2,3,4,6,8,12,16,24,32,36):
                print(h,h+1,format(tail,'.20f'))


def clock(t):
    return 2*t+2*t.sqrt()/3


def inv(y):
    return ((1+18*y).sqrt()-1)/6   # square root of the inverse


def filtered(prefix,k,x):
    """Apply the cascade on each interval in v, where v = sqrt(t)."""
    end=x.sqrt()
    left=ONE
    p=bisect_right(prefix,clock(ONE))-1
    history=[D(0)]*k
    while left<end:
        b=prefix[p]
        step=prefix[p+1]-b
        right=min(end,inv(D(prefix[p+1])))
        a,d,c=-D(b)/step,TWO/(3*step),TWO/step
        f={0:a*a-a+ONE/9,1:d*(2*a-1),2:c*(2*a-1)+d*d,3:2*c*d,4:c*c}
        for i in range(k):
            w=2**(i+2)
            F={r:v*w/(w+r) for r,v in f.items()}
            F[-w]=(history[i]-sum(v*left**r for r,v in F.items()))*left**w
            history[i]=sum(v*right**r for r,v in F.items())
            for r,v in F.items():
                f[r]=f.get(r,D(0))-v
        p+=1
        left=right
    return sum(v*end**r for r,v in f.items())


def predict(n):
    """Compute the approximation in the corollary, without any value at n."""
    j=budget(n)
    power=D(n).sqrt()
    stream=coefficients()
    H=0
    for _ in range(j):
        H+=power*next(stream)
        power=power.sqrt()
    wave=[inv(D(n))**2]
    while wave[-1].sqrt()>2**(len(wave)-1):
        wave.append(wave[-1].sqrt())
    m=len(wave)-1
    assert m>=2 and n>16
    r=m-1
    # The integrals need only an initial table through the last two scales.
    cap=isqrt(16*n)
    short=min(cap,isqrt(int(8*clock(wave[r])))+2)
    small=direct(short)
    assert small[-1]>clock(wave[r])
    seen=set()

    @lru_cache(None)
    def at(i):
        assert 1<=i<=cap<n
        if i<=short:
            return small[i]
        seen.add(i)
        return value(i)

    ans=-ONE/18
    for i,w in enumerate(wave[:r]):
        y=D(n) if i==0 else clock(w)
        a,b=1,min(cap,isqrt(int(8*y))+2)
        assert at(a)<=y<at(b)
        while b-a>1:
            mid=(a+b)//2
            if at(mid)<=y:
                a=mid
            else:
                b=mid
        v=(y-at(a))/(at(b)-at(a))
        assert 0<=v<1
        ans+=(-1)**i*(v*(v-1)+ONE/6)
    ans+=(-1)**r*(filtered(small,r,wave[r])-filtered(small,r+1,wave[r+1]))
    return j,m,H,ans,short,len(seen),max([short,*seen])


def main():
    assert __debug__
    moving_check()
    print("Early arc brackets via bisection, independent of the descent to a_n")
    print("log10 n | J | m | prefix | other probes | largest index | Omega | signed Z_J | omitted powers / n")
    saved={}
    for p in (6,12,24,36,45,60,70,100):
        n=10**p
        with localcontext() as ctx:
            ctx.prec=190
            saved[p]=predict(n)
    # Read the answers only after all estimates have been made.
    logs=Path(__file__).resolve().parent.parent/'logs'
    exact={int(n):int(a) for n,k,a in (row.split() for row in
           (logs/'lean-access.txt').read_text().splitlines())}
    refs={int(row[0]):row for row in (s.split() for s in
          (logs/'quet-waves.txt').read_text().splitlines()) if len(row)==9 and row[0].isdigit()}
    with localcontext() as ctx:
        ctx.prec=190
        for p,(j,m,H,o,short,num,last) in saved.items():
            n=10**p
            ref=refs[p]
            assert m==int(ref[1]) and abs(o-D(ref[7]))<D('6e-13')
            delta=D(n)/2-D(exact[n])/n-H
            power=D(n).sqrt()
            cs=coefficients()
            total=D(0)
            for _ in range(36):
                total+=next(cs)*power
                power=power.sqrt()
            assert abs(delta+H-total-D(ref[6]))<D('6e-13')
            assert abs(total-H)<=TWO**(-D(3*j)/2)
            print(p,j,m,short,num,last,*[format(v,'.12f') for v in (o,(-1)**j*(delta-o),total-H)])
    print("PASS")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
