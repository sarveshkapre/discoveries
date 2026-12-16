"""Two independent exact computations of the ceiling for additive answer scores."""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import json, random

def powers(n):
    return [s for k in range(n, 0, -1) for s in combinations(range(n), k)]

def potentials(B, S, T):
    n=len(B)
    # Integer score differences are scaled by n+1, enough for one positive unit per edge.
    edges=[(j,t,(n+1)*(B[i][j]-B[i][t])+1) for i,t in zip(S,T) for j in range(n) if j!=t]
    a=[0]*n
    for _ in range(n):
        changed=False
        for j,t,gap in edges:
            if a[t]<a[j]+gap:
                a[t]=a[j]+gap
                changed=True
        if not changed:
            return a
    return None

def lis(p):
    return max(len(s) for s in powers(len(p)) if all(p[i]<p[j] for i,j in zip(s,s[1:])))

def audit(B, family):
    n=len(B)
    sets=powers(n)
    @lru_cache(None)
    def best(s, sorted_t):
        counts=[]
        for t in permutations(sorted_t):
            counts.append((sum(B[i][j] for i,j in zip(s,t)),t))
        counts.sort(reverse=True)
        return counts[0][1] if len(counts)==1 or counts[0][0]>counts[1][0] else None
    @lru_cache(None)
    def feasible(s,t):
        by_assignment=best(s,tuple(sorted(t)))==t
        a=potentials(B,s,t)
        assert by_assignment == (a is not None), (B,s,t)
        if a is not None:
            for i,j in zip(s,t):
                scores=[(n+1)*v+a[k] for k,v in enumerate(B[i])]
                assert scores.count(max(scores))==1 and scores[j]==max(scores)
        return by_assignment
    hist=Counter()
    moments=[0]*(n+1)
    example={}
    for p in permutations(range(n)):
        active=[s for s in sets if feasible(s,tuple(p[i] for i in s))]
        k=len(active[0])
        hist[k]+=1
        for s in active:
            moments[len(s)]+=1
        if family=='monge': assert k==lis(p)
        if str(k) not in example:
            s=active[0]
            example[str(k)]={'permutation':p,'countries':s,'scaled_bias':potentials(B,s,tuple(p[i] for i in s))}
    # The expected number of feasible k-subsets equals C(n,k)/k! if every relevant submatrix optimum is unique.
    for k in range(1,n+1):
        total=factorial(n)*comb(n,k)//factorial(k)
        assert moments[k]<=total
        if family=='monge':assert moments[k]==total
    avg=sum(k*v for k,v in hist.items())/factorial(n)
    bound=sum(min(1,comb(n,k)/factorial(k)) for k in range(1,n+1))
    assert avg<=bound+1e-12
    return dict(n=n,B=B,hist=dict(hist),average=avg,union_bound=bound,subset_counts=moments,
                certificates=example,checks=feasible.cache_info().currsize)


from bisect import bisect_left
from math import prod

def fast_lis(p):
    tails=[]
    for v in p:
        i=bisect_left(tails,v)
        if i==len(tails):tails.append(v)
        else:tails[i]=v
    return len(tails)
def rank(bits):
    pivots={}
    for v in bits:
        while v:
            h=v.bit_length()
            if h in pivots:v^=pivots[h]
            else:
                pivots[h]=v
                break
    return len(pivots)
def certify(n,k,verify_rank,matrices):
    ps=list(permutations(range(n)));sub=list(combinations(range(n),n-k))
    indices={};profiles=[]
    for p in ps:
        row=[]
        for s in sub:
            f=(s,tuple(p[i] for i in s))
            row.append(indices.setdefault(f,len(indices)))
        profiles.append(row)
    expected=sum(fast_lis(p)>=k for p in ps)
    if verify_rank:
        measured=rank(sum(1<<j for j in row) for row in profiles)
        assert measured==expected
    else:measured=None
    audit=[]
    for label,B in matrices:
        scores=[sum(B[i][j] for i,j in enumerate(p)) for p in ps]
        best=[None]*len(indices);winners=[None]*len(indices)
        for i in sorted(range(len(ps)),key=scores.__getitem__,reverse=True):
            for j in profiles[i]:
                if best[j] is None:best[j]=scores[i];winners[j]=i
                elif best[j]==scores[i]:winners[j]=None
        with_witness={i for i in winners if i is not None}
        assert len(with_witness)<=expected
        if label=='monge':
            assert with_witness=={i for i,p in enumerate(ps) if fast_lis(p)>=k}
        if label=='zero':assert len(with_witness)==(factorial(n) if k==1 else 0)
        witness={i:j for j,i in enumerate(winners) if i is not None}
        for i in with_witness:
            assert witness[i] in profiles[i]
        # Verify triangular pivots without relying on the rank helper: each pivot occurs for
        # the first time at its claimed row, and each selected row has a different pivot.
        seen=set()
        for i in sorted(range(len(ps)),key=scores.__getitem__,reverse=True):
            if i in with_witness:assert witness[i] not in seen
            seen.update(profiles[i])
        audit.append({'panel':label,'count':len(with_witness)})
    return dict(n=n,k=k,rank_mod2=measured,lis_tail=expected,witness_counts=audit,columns=len(indices))
def tableau_shape_counts(n):
    def parts(left,bound):
        if not left:yield ()
        for top in range(1,min(left,bound)+1):
            for rest in parts(left-top,top):yield (top,)+rest
    counts=Counter()
    for p in parts(n,n):
        hooks=[p[i]-j+sum(length>j for length in p[i+1:]) for i,row in enumerate(p) for j in range(row)]
        f=factorial(n)//prod(hooks)
        counts[p[0]]+=f*f
    assert sum(counts.values())==factorial(n)
    return counts
def run():
    checked = []
    for n in range(2,8):
        if n < 7:
            panels={'monge':[[i*j for j in range(n)] for i in range(n)],
                    'ties':[[0]*n for _ in range(n)]}
            for t in range(10):
                rng=random.Random(41317+t+19*n)
                panels['random-'+str(t)]=[[rng.randrange(-30000,30001) for _ in range(n)] for _ in range(n)]
            tests=[(name,audit(B,name)) for name,B in panels.items()]
            mats=list(panels.items())
        else:
            rng=random.Random(79111)
            mats=[('rand-'+str(z),[[rng.randrange(-8,9) for _ in range(n)] for _ in range(n)]) for z in range(10)]
            mats.append(('monge',[[i*j for j in range(n)] for i in range(n)]))
        mats.append(('zero',[[0]*n for _ in range(n)]))
        for k in range(1,n+1):
            data=certify(n,k,True,mats)
            if n<7:
                for (name,test),chk in zip(tests,data['witness_counts']):
                    assert name==chk['panel']
                    assert chk['count']==sum(c for t,c in test['hist'].items() if t>=k)
            checked.append(data)
    totals={}
    for n in (2,3,4,5,6,7,8,10,12,16,24,32,48):
        h=tableau_shape_counts(n)
        if n<=7:
            assert h==Counter(fast_lis(p) for p in permutations(range(n)))
        totals[n]=dict(correct=sum(k*v for k,v in h.items()),total=n*factorial(n),hist=dict(h))
    assert totals[4]['correct']==58
    return dict(tests=checked,ceilings=totals)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(run(),indent=1))
