"""Verify witnesses by submatrix enumeration and strict bias inequalities."""
import itertools,json
from collections import Counter
from pathlib import Path
here=Path(__file__).resolve().parent
from incidence import powers,potentials

def evaluate(B,ps):
    n=len(B);best={}
    for s in powers(n):
        for pool in itertools.combinations(range(n),len(s)):
            orders=sorted(((sum(B[i][j] for i,j in zip(s,t)),t) for t in itertools.permutations(pool)),reverse=True)
            if len(orders)==1 or orders[0][0]>orders[1][0]:best[s,pool]=orders[0][1]
    orders=powers(n);out=[]
    for p in ps:
        for s in orders:
            t=tuple(p[j] for j in s)
            if best.get((s,tuple(sorted(t))))==t:break
        else:raise AssertionError('no match')
        if s:
            a=potentials(B,s,t);assert a is not None
            winners=[]
            for i in range(n):
                row=[(n+1)*b+pref for b,pref in zip(B[i],a)]
                if i in s:assert row.count(max(row))==1 and row[p[i]]==max(row)
                winners.append(row.index(max(row)))
            assert sum(y==j for y,j in zip(winners,p))==len(s)
        out.append(len(s))
    return out

def monotone(n,u,v):
    inv=[u.index(i) for i in range(n)]
    return [[inv[i]*v[j] for j in range(n)] for i in range(n)]

def profile(x,y):
    best=[max(a,b) for a,b in zip(x,y)]
    return dict(score=sum(best),separate=[sum(x),sum(y)],hist=dict(Counter(best)),
            tails=[sum(a>=k for a in best) for k in range(1,8)],
            overlap=[sum(min(a,b)>=k for a,b in zip(x,y)) for k in range(1,8)])

def run():
    small={}
    for n in range(3,8):
        ps=list(itertools.permutations(range(n)))
        first=evaluate(monotone(n,ps[0],ps[0]),ps)
        second=evaluate(monotone(n,ps[0],ps[-1]),ps)
        upper=sum(min(len(ps),2*sum(v>=k for v in first)) for k in range(1,n+1))
        data=profile(first,second)
        assert data['score']==[14,70,396,2628,20270][n-3]
        assert upper==(data['score'] if n<7 else 20670)
        small[n]=dict(reverse=data,union_cap=upper)
    pairs={}
    for value,matrices in json.loads((here/'tables.json').read_text()).items():
        assert len(matrices)==2
        table=[]
        for a in matrices:
            assert len(a)==49 and all(type(x)==int for x in a)
            raw=[x*(1<<50)+(1<<k) for k,x in enumerate(a)]
            B=[raw[r:r+7] for r in range(0,49,7)]
            table.append(evaluate(B,ps))
        data=profile(*table)
        assert data['score']==int(value)
        pairs[value]=data
    return dict(ordered=small,arbitrary=pairs)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(run(),indent=1))
