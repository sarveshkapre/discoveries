"""Independent chord check in Z[z]/Phi_(8n), with z = exp(pi*i/(4n)).
No floating point tolerances. Generate chords from the endpoints. For a
given axis pair m, m + 2n the sets of levels agree by quarter-turn rotation.
"""
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import combinations
import sys

def divide(a,b):
    q = [0]*(len(a)-len(b)+1)
    for i in reversed(range(len(q))):
        x = q[i] = a[i+len(b)-1]
        if x:
            for j, c in enumerate(b):
                a[i+j] -= x*c
    assert not any(a)
    return q

@lru_cache(None)
def cyclotomic(n):
    a = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d == 0:
            a = divide(a,cyclotomic(d))
    return a

def chords(n,axis):
    # The two endpoints have indices summing to axis modulo 4n.
    # Store a signed level i = 2n - angular distance, in pi/(4n) units.
    levels = set()
    for x in range(4*n):
        y = (axis-x)%(4*n)
        if x>=y:
            continue
        t=(2*x-axis)%(8*n)
        t=min(t,8*n-t)
        levels.add(2*n-t)
    assert levels==set(range(-2*n+2-axis%2,2*n,2))
    return sorted(levels)

def check(n):
    p=cyclotomic(8*n)
    powers=[[1]+[0]*(len(p)-2)]
    for i in range(8*n):
        v=powers[-1]
        powers.append([a-v[-1]*b for a,b in zip([0]+v[:-1],p)])
    assert powers[-1]==powers[0]
    # Balanced radix is injective on the possible signed coefficient vectors.
    B = 1+16*max(max(map(abs,v)) for v in powers)
    def pack(v):
        a=0
        for x in v:
            a=a*B+x
        return a
    hh={t:pack(powers[2*n-t])+pack(powers[t-2*n-1]) for t in range(1-2*n,2*n)}
    assert all(hh[t]==-hh[-t] for t in hh)
    total=0
    extra=Counter()
    lengths=Counter()
    for axis in (0,1):
        levels=chords(n,axis)
        assert levels==chords(n,axis+2*n)
        pairs=defaultdict(list)
        for a,b in combinations(levels,2):
            pairs[hh[b]-hh[a]].append((max(-a,b),min(-a,b)))
        for length,group in pairs.items():
            for i,j in group:
                for k,l in group:
                    if i+k>2*n:
                        continue
                    total+=1
                    lengths[length]+=1
                    if i>k: extra[i,j,k,l]+=1
    predicted=set()
    if n%3==0:
        r=4*n//3
        predicted.update((r+k,k-r,k,0) for k in range(2,n//3+1,2))
    if n%15==0:
        predicted.update(tuple(x*(n//15) for x in row) for row in
             ((18,-10,6,0),(18,-6,10,0),(18,0,10,6),(22,-10,6,2)))
    assert extra==Counter({s:4 for s in predicted}),(n,extra,predicted)
    assert total*n==n*n*(2*n-1)+(8*n*(n//6) if n%3==0 else 0)+(32*n if n%15==0 else 0)
    E=(n//6 if n%3==0 else 0) + (4 if n%15==0 else 0)
    freq=Counter(lengths.values())
    assert len(lengths)==n*(n+1)//2
    assert freq[1]==n and freq[4]==n*(n-1)//2-E and freq[12]==E
    return n*total
if __name__=='__main__':
    indic=[1,12,45,112,225,444,637,960,1449,1900,2541,3504,4225,5292,7245,7936]
    ns=sorted(set(range(1,(int(sys.argv[1]) if len(sys.argv)>1 else 80)+1))|{90,105,120,165,210})
    for n in ns:
        result=check(n)
        if n<=16: assert indic[n-1]==result
        print(n,result,flush=True)
    print('CHORD COUNTS AND TYPES AND LENGTH HISTOGRAMS VERIFIED',len(ns))
