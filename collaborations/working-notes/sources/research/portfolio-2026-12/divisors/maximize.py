"""Search for large equal-sigma fibers with the prescribed profiles."""
from itertools import permutations
from math import prod
from search import primes, f, sigpow
from flint import fmpz
from functools import lru_cache
from sys import argv
@lru_cache(maxsize=200000)
def isprime(n):
    if n<2: return False
    if n>7 and (n%3==0 or n%5==0 or n%7==0): return False
    return bool(fmpz(n).is_prime())
def divisors(pairs):
    a=[1]
    for p,e in pairs:a=[v*p**j for j in range(e+1) for v in a]
    return a
def go(r,n):
    z=primes(n)
    best=0;prev=10**80
    tested=set()
    for x,y in permutations(primes(24),2):
        if r==1 and (x,y)!=(2,7):continue
        base=2*sigpow(x,6)*sigpow(y,2)
        fac=f(base)
        prof=(4,3,2)+(1,)*(3-r)
        if len(fac)>len(prof):continue
        assert len(fac)>=3
        for e in sorted(set(permutations(prof)),reverse=True):
            fixed=tuple((p,i-fac[p]) for p,i in zip(fac,e))
            if any(t<0 for p,t in fixed) or fixed[0][1]<2:continue
            add=len(prof)-len(fac)
            if add>2: continue
            for extra in ([()] if add==0 else (((p,) for p in z) if add==1 else ((p,q) for p in z[:17] for q in z if p!=q))):
                if any(t in fac for t in extra):continue
                pairs=fixed+tuple(zip(extra,e[len(fac):]))
                c=prod(p**k for p,k in pairs)
                if (x,y,c) in tested:continue
                tested.add((x,y,c))
                if c>=2**62:continue
                vals=[]
                for d in divisors(pairs):
                    if d%2 or d*d>=c or (c//d)%2:continue
                    u,v=d-1,c//d-1
                    if u not in (x,y) and v not in (x,y) and isprime(u) and isprime(v):
                        vals.append((u,v))
                if len(vals)>best or (len(vals)==best and c<prev):
                    best=len(vals);prev=c
                    print(r,len(vals),x,y,c,pairs,sorted(vals),flush=True)
if __name__=='__main__':go(int(argv[1]),int(argv[2]))
