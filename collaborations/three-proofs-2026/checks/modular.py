"""Test the bit-bounded interpolation in the random-access corollary.

This implementation uses residues even for the inner sample calls. Its
arithmetic is deliberately distinct from the direct small-order formulas
in jumps.py. It is a numerical check, outside the Lean proof.
"""
from functools import lru_cache
from math import factorial
from random import Random
from jumps import direct, jump as integer_jump, value


def evaluator(limit,mod):
    assert limit>=2 and mod>limit
    # All these inverses must exist, even for a composite modulus.
    inv=[pow(h,-1,mod) for h in range(1,limit+1)]

    def newton(samples,t):
        y=0
        choose=1
        for j,c in enumerate(samples):
            y=(y+c*choose)%mod
            choose=(choose*(t-j)*inv[j])%mod
        return y

    @lru_cache(maxsize=1024)
    def differences(x):
        d=1<<(len(x)-1)
        assert d<limit
        row=[0]
        for i in range(d):
            children=tuple((x[j]+jump(i,x[:j]))%mod for j in range(1,len(x)))
            row.append((row[-1]+jump(x[0],children))%mod)
        delta=[]
        while row:
            delta.append(row[0])
            row=[(b-a)%mod for a,b in zip(row,row[1:])]
        return tuple(delta)

    def jump(t,x):
        if not x:
            return t%mod
        return newton(differences(tuple(i%mod for i in x)),t%mod)
    return jump


def bounded(n):
    assert n>=4
    k=((n-1).bit_length()-1).bit_length()
    L=1<<k
    assert (1<<(L//2))<n<=1<<L
    cap=(n+1)**(2*L)
    mod=1+factorial(L)*cap
    jump=evaluator(L,mod)
    p=1
    prefix=[1]
    x=(1,)*(k+1)
    while True:
        g=max(v for v in prefix if v<=p)
        y=tuple(v+jump(g,x[:i]) for i,v in enumerate(x))
        assert all(u<v<=cap for u,v in zip(x,y))
        if y[k-1]>n:
            break
        x=y
        prefix.append(x[0])
        p+=1
    initial=p
    assert p<=16
    steps=0
    for j in reversed(range(k)):
        lo,hi=0,g
        assert x[j]<=n<x[j]+jump(g,x[:j])<=cap
        while hi>lo+1:
            steps+=1
            i=(lo+hi)//2
            if x[j]+jump(i,x[:j])>n:
                hi=i
            else:
                lo=i
        assert x[j]+jump(lo,x[:j])<=n<x[j]+jump(lo+1,x[:j])<=cap
        p,g=x[0]+lo,x[0]
        x=tuple(x[i]+jump(lo,x[:i]) for i in range(1,j+2))
        assert all(v<=cap for v in x)
    assert p==n
    return x[0],(n,k,initial,steps,mod.bit_length())


def main():
    rnd=Random(94589)
    calls=0
    for k in range(1,6):
        L=1<<k
        # Include composite moduli and ensure input residues wrap.
        m=(factorial(L)+1)**2
        jump=evaluator(L,m)
        for _ in range(18):
            x=tuple(rnd.randrange(0,5*m) for _ in range(k))
            t=rnd.randrange(2*m,5*m)
            assert jump(t,x)==integer_jump(t,x)%m
            calls+=1
    try:
        evaluator(4,24)
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a noninvertible factorial")
    print(calls,"large arbitrary input comparisons under modular reduction passed.")
    a=direct(100000)
    inputs=set(range(4,257))
    for i in range(2,5):
        edge=1<<(1<<i)
        inputs.update([edge-1,edge,edge+1])
    inputs.update(rnd.sample(range(257,65000),60))
    large=[100000,10**6,10**8,10**9,2**32-1,2**32]
    print("n, jump depth, starting index, bisections, modulus bits")
    for n in sorted(inputs.union(large)):
        v,info=bounded(n)
        assert v==(a[n] if n<len(a) else value(n))
        if n in large or n in (4,16,17,256,257,65536,65537):
            print(*info)
    print("Complete modular descents checked:",len(inputs.union(large)))
    print("PASS")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
