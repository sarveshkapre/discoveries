"""Search a fixed family for many preimages of one divisor sum."""
from itertools import combinations, permutations
from collections import defaultdict
from math import prod, isqrt
from functools import cache

@cache
def f(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p+=1+(p>2)
    if n!=1:out[n]=1
    return out
def sigpow(p,k):
    return (p**(k+1)-1)//(p-1)
def primes(u):
    return [p for p in range(2,u+1) if all(p%t for t in range(2,isqrt(p)+1))]

def run(limit=800):
    z=primes(limit)
    coeff=defaultdict(list)
    for u,v in combinations(z,2):coeff[(u+1)*(v+1)].append((u,v))
    # At most four occupied primes in case r=2. One of them is 2.
    byk={1:{},2:{}}
    for x,y in permutations(primes(50),2):
        base=sigpow(x,6)*sigpow(y,2)
        if len(f(base))>4:continue
        for c,pairs in coeff.items():
            if len(pairs)<2:continue
            fac=f(base*c)
            if len(fac)>5 or max(fac.values())>4:continue
            a=sorted(x**6*y*y*u*v for u,v in pairs if x not in (u,v) and y not in (u,v))
            if len(a)<2:continue
            pf=sorted(set(fac)|{2})
            for r in (2,1):
                if len(pf)>6-r:continue
                profile=(4,3,2)+(1,)*(3-r)
                for patt in set(permutations(profile)):
                    if any(e<fac.get(q,0)+(q==2) for q,e in zip(pf,patt)):continue
                    new=[p for p in z if p not in pf][:len(profile)-len(pf)]
                    k=prod(p**e for p,e in zip(pf+new,patt))//(base*c)
                    val=(len(a),-max(a),x,y,c,a)
                    if k not in byk[r] or byk[r][k]<val:byk[r][k]=val
    rows=sorted(((min(byk[1][k][0],byk[2][k][0]),-k,byk[1][k],byk[2][k]) for k in byk[1].keys()&byk[2].keys()),reverse=True)
    print(len(rows))
    for t in rows[:6]:print(t)
if __name__=='__main__':run()
