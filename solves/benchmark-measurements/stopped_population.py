"""Identify full-score laws and stable population functionals under exchangeable verification trials."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import json


def terminal_states(n,k):
    failures=n-k+1
    return [(False,t) for t in range(failures,n+1)] + [(True,t) for t in range(k,n+1)]


def kernel(n,k):
    rows=[]
    for won,t in terminal_states(n,k):
        threshold=k if won else n-k+1
        row=[]
        for s in range(n+1):
            count=s if won else n-s
            remaining=count-threshold
            ways=comb(t-1,threshold-1)*comb(n-t,remaining) if 0<=remaining<=n-t else 0
            row.append(Q(ways,comb(n,count)))
        rows.append(row)
    assert all(sum(col)==1 for col in zip(*rows))
    return rows


def inverse(matrix):
    n=len(matrix)
    a=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        pivot=next(i for i in range(j,n) if a[i][j])
        a[j],a[pivot]=a[pivot],a[j]
        scale=a[j][j]
        a[j]=[x/scale for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                mult=a[i][j]
                a[i]=[x-mult*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def mean_score(n,k,won,t):
    if t==1:
        return Q(won)
    return Q(k-1 if won else t-(n-k+1),t-1)


def outputs(n,k,include_witness=False):
    mat=kernel(n,k)
    inv=inverse(mat)
    states=terminal_states(n,k)
    columns=[list(c) for c in zip(*inv)]
    size,i,j=max((sum(abs(a-b) for a,b in zip(columns[i],columns[j]))/2,i,j)
                 for i,j in combinations(range(n+1),2))
    diff=[(a-b)/size for a,b in zip(columns[i],columns[j])]
    positive=[max(0,x) for x in diff]
    negative=[max(0,-x) for x in diff]
    assert sum(positive)==sum(negative)==1
    signal=[dot(r,diff) for r in mat]
    assert sum(map(abs,signal))/2==1/size
    estimate=[mean_score(n,k,*state) for state in states]
    assert all(dot(estimate,col)==Q(s,n) for s,col in enumerate(zip(*mat)))
    result={'n':n,'k':k,'inverse_tv_exact':str(size),'terminal_tv_exact':str(1/size),
            'critical_terminal_states':[states[i],states[j]],'bounded_mean':True}
    if include_witness:
        result.update({'law_plus':list(map(str,positive)),'law_minus':list(map(str,negative)),
                       'mean_scores':list(map(str,estimate))})
    return result


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps([outputs(n,k,n==20 and k==17) for n,k in ((8,4),(12,10),(16,14),(20,10),(20,17),(20,19),(24,21),(32,27))],indent=2))
