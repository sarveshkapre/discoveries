"""Enumerate exponent profiles allowed by three simultaneous identities."""
from math import prod
from functools import cache
from collections import defaultdict
@cache
def sigma(n):
    return sum(d for d in range(1,n+1) if n%d==0)

@cache
def parts(total,upper,length):
    if length==0:
        return [()] if total==0 else []
    if total<length or total>upper*length:
        return []
    return [(a,)+p for a in range(1,min(upper,total)+1) for p in parts(total-a,a,length-1)]

def tau(profile):
    return prod(e+1 for e in profile)

def profiles(k):
    for w in range(1,k+1):
        l=sigma(w)
        total=sigma(k)
        if l>total: continue
        nprof=parts(k,k,w)
        targets=defaultdict(list)
        for a in nprof:
            targets[sigma(tau(a))].append(a)
        if max(targets)<(total-l+2)*2**(l-1): continue
        for b in parts(total,total,l):
            for a in targets.get(tau(b),()):
                yield a,b

if __name__=='__main__':
    for k in range(1,16):
        rows=list(profiles(k))
        print(k,len(rows),rows[:5])
