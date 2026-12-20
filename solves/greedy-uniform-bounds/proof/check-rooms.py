"""Weighted room on a three-dimensional torus. Pure integer arithmetic."""
from collections import Counter

def rooms(n,p,q,a,b,c,t):
    totals=Counter()
    for j in range((n-1)//t+1):
        for z in range(n-j*t):
            k,Z=divmod(z-j*c,n//2)
            for y in range(n-j*t-z):
                l,Y=divmod(y-j*b-k*q,n//2)
                for x in range(n-j*t-z-y):
                    X=(x-j*a-k*p-l*(n//2))%n
                    totals[X,Y,Z]+=n-j*t-z-y-x
    return len(totals),max(totals.values()),sum(m==n for m in totals.values())

# Also replay the function printed in the manuscript, kept as plain source.
def count(n,P,Q,a,b,c,H):
    total = {}
    for j in range((n-1)//H+1):
        for z in range(n-j*H):
            k,Z = divmod(z-j*c,n//2)
            for y in range(n-j*H-z):
                l,Y = divmod(y-j*b-k*Q,n//2)
                for x in range(n-j*H-z-y):
                    _,X = divmod(x-j*a-k*P-l*(n//2),n)
                    key = (X,Y,Z)
                    r = n-j*H-z-y-x
                    total[key] = total.get(key,0)+r
    vals = list(total.values())
    return len(vals),max(vals),vals.count(max(vals))

if __name__=='__main__':
    from pathlib import Path
    import inspect
    article=Path(__file__).with_name("effective.tex").read_text(encoding="ascii")
    assert inspect.getsource(count).strip() in article
    assert count(12,4,2,9,3,3,3)==(357,12,15)
    assert count(24,18,6,7,5,5,7)==(2629,24,9)
    assert count(24,18,6,5,7,5,7)==(2629,24,9)
    assert __debug__
    assert rooms(12,4,2,9,3,3,3)==(357,12,15)
    assert rooms(24,18,6,7,5,5,7)==(2629,24,9)
    assert rooms(24,18,6,5,7,5,7)==(2629,24,9)
    assert rooms(12,4,2,7,-1,3,3)[1]==18
    assert rooms(12,4,2,9,3,3,2)[1]>12
    assert rooms(24,18,6,7,5,5,6)[1]>24
    print("Three upper bounds and three rejected changes checked.")
