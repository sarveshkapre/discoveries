"""Exact random access to A094589 via polynomial jumps.

Only the standard library is used. Try "python3 -B checks/jumps.py 10^45".
The entry 'x[i]' is the (i+1)-fold iterate at one parent. The evaluator
is defined on arbitrary nonnegative inputs, also outside an actual block.
"""
from bisect import bisect_right
from functools import lru_cache
from math import comb
import sys


def evaluate(coefficients, t):
    """Newton form, at nonnegative integral t."""
    return sum(v*comb(t,j) for j,v in enumerate(coefficients) if v)


def differences(row):
    ans = []
    while row:
        ans.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    return tuple(ans)


@lru_cache(maxsize=512)
def polynomial(x):
    """Coefficients of J_k(t,x), k=len(x), in the binomial basis."""
    k = len(x)
    if k == 0:
        return (0,1)
    if k == 1:
        return (0,x[0])
    if k == 2:
        return (0,x[0]*x[1],x[0]**2)
    polys = [polynomial(x[:i]) for i in range(1,k)]
    row = [0]
    for i in range(1 << (k-1)):
        y = tuple(z+evaluate(poly,i) for z,poly in zip(x[1:],polys))
        row.append(row[-1]+jump(x[0],y))
    return differences(row)


def jump(t,x):
    """The short cases are expanded for speed."""
    if len(x)==0:
        return t
    a=x[0]
    if len(x)==1:
        return t*a
    b=x[1]
    if len(x)==2:
        return t*a*b+comb(t,2)*a*a
    if len(x)==3:
        c=x[2]
        h=comb(t,2)
        q=t*(t-1)*(2*t-1)//6
        u=t*b*c+h*a*(c+b*b)+q*a*a*b+((q-h)*b*a*a+(h*h-q)*a**3)//2
        return a*u+comb(a,2)*(t*b*b+2*h*a*b+q*a*a)
    return evaluate(polynomial(x),t)


def value(n,k=None,trace=False):
    """Return a(n) exactly. With trace=True, also give the descent.

    Choose any fixed k >= 1. The n-dependent default is a heuristic for
    the example sizes in this paper. Very large k is expensive.
    """
    if not isinstance(n,int) or n < 1:
        raise ValueError('n should be a positive integer')
    if k is None:
        k=1
        while n.bit_length() > (7+k)*(1 << k):
            k+=1
    if k < 1:
        raise ValueError('depth should be positive')
    p=1
    x=(1,)*(k+1)
    prefix=[0,1]
    while True:
        g=prefix[bisect_right(prefix,p)-1]
        y=tuple(x[j]+jump(g,x[:j]) for j in range(k+1))
        if y[k-1] > n:
            break
        x=y
        prefix.append(x[0])
        p+=1
    # Invariant T_{j+1}(p) <= n < T_{j+1}(p+1).
    history=[]
    for j in range(k-1,-1,-1):
        assert len(x)==j+2
        poly=polynomial(x[:j])
        lo,hi=0,g
        assert x[j] <= n < x[j]+evaluate(poly,g)
        while hi-lo>1:
            t=(lo+hi)//2
            if x[j]+evaluate(poly,t)<=n:
                lo=t
            else:
                hi=t
        assert x[j]+jump(lo,x[:j]) <= n < x[j]+jump(lo+1,x[:j])
        history.append((p,x[0],g,lo))
        p,g=x[0]+lo,x[0]
        x=tuple(x[i]+jump(lo,x[:i]) for i in range(1,j+2))
    assert p==n
    return (x[0],history) if trace else x[0]


def literal(t,x):
    """Evaluate the defining finite sums without interpolation."""
    if not x:
        return t
    if len(x)==1:
        return t*x[0]
    ans=0
    for i in range(t):
        y=tuple(x[j]+literal(i,x[:j]) for j in range(1,len(x)))
        ans+=literal(x[0],y)
    return ans


def direct(n):
    """A direct, independent prefix using a moving inverse index."""
    a=[0,1]
    q=1
    for i in range(1,n):
        while q+1<len(a) and a[q+1]<=i:
            q+=1
        a.append(a[i]+a[q])
    return a


if __name__=='__main__':
    for arg in sys.argv[1:]:
        n=10**int(arg[3:]) if arg.startswith('10^') else int(arg)
        print(n,value(n))
