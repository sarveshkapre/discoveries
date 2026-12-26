"""Exact dual certificates for every ordered matching prefix. Python 3.10+.
Run with --generate for the optional numerical search. Plain replay uses only stdlib.
"""
import itertools as it
from fractions import Fraction as F
from collections import defaultdict
import json, sys
from pathlib import Path

def check(ok, why):
    if not ok:
        raise ValueError(why)

def graphs(n):
    # Seat labels are arrival indices. Drop the last vertex on C7 only after
    # building the entire cycle. Every subset used below avoids the last vertex.
    out = defaultdict(set)
    total = hits = 0
    for order in it.permutations(range(n)):
        total += 1
        path = order + ((order[0],) if n == 7 else ())
        E = {2**i + 2**j for i,j in zip(path,path[1:])}
        pre = tuple(sorted(e for e in E if e < 16))
        if len(pre)==2 and pre[0] | pre[1]==15:
            hits += 1
            out[pre].add(tuple(sorted(e for e in E if e<64)))
    print(n, 'vertices:', hits, 'matching orders among',total, 'prefixes', len(out))
    check(len(out)==3 and all(len(g)==24 for g in out.values()), 'matching coverage')
    return dict(out)

def lin(*terms):
    r=defaultdict(int)
    for a,x in terms:
        for i,b in x.items():
            r[i]+=a*b
    return {i:b for i,b in r.items() if b}

# Column 0 is the constant. All forms are constrained to be nonnegative.
def con(x):
    return {0:x} if x else {}

def model(completions, shared=True):
    cols={}
    rows=[]
    def H(mask):
        T = mask & 63
        # H(T,S) = H(T) for qualified sets and H(T)+4 otherwise.
        r=con(4) if mask&64 and not any((T&e)==e for e in E) else {}
        if T:
            key=(None if shared and T<16 else E,T)
            r[cols.setdefault(key,len(cols)+1)] = 1
        return r
    for E in sorted(completions):
        h=[H(i) for i in range(128)]
        for i in range(6):
            rows.append(lin((1,con(7)),(-1,h[1<<i])))
        for i in range(7):
            rows.append(lin((1,h[127]),(-1,h[127^(1<<i)])))
        for i,j in it.combinations(range(7),2):
            a,b=1<<i,1<<j
            for z in range(128):
                if not z&(a|b):
                    rows.append(lin((1,h[z|a]),(1,h[z|b]),(-1,h[z]),(-1,h[z|a|b])))
    # Remove constants and duplicates. No averaging or exchangeability assumed.
    rows=[dict(r) for r in dict.fromkeys(tuple(sorted(x.items())) for x in rows)]
    check(all(x.get(0,0)>=0 for x in rows if not any(x)), 'negative constant')
    return [x for x in rows if any(x)],len(cols),H

def targets(pre,H):
    pairs=[[x for x in (1,2,4,8) if e&x] for e in pre]
    def info(a,b,z=0):
        return lin((1,H(a|z)),(1,H(b|z)),(-1,H(z)),(-1,H(a|b|z)))
    for a in pairs[0]+pairs[1]:
        yield f'H{a}>=7',lin((1,H(a)),(-1,con(7)))
    for a,b in it.product(*pairs):
        d=lin((1,info(a,b)),(-1,con(1)))
        yield f'I{a},{b}>=1',d
        yield f'I{a},{b}<=1',lin((-1,d))
    for (c,d),others in it.permutations(pairs):
        for a in others:
            yield f'I{c},{d}|{a}<=0',lin((-1,info(c,d,a)))

def searcher(rows,n):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    entries=[(k,i-1,-x) for k,r in enumerate(rows) for i,x in r.items() if i]
    i,j,data=zip(*entries)
    A=coo_matrix((data,(i,j)),shape=(len(rows),n)).tocsr()
    b=np.array([r.get(0,0) for r in rows])
    def solve(target):
        obj=[target.get(i,0) for i in range(1,n+1)]
        res=linprog(obj,A_ub=A,b_ub=b,bounds=(None,None),method='highs-ds')
        check(res.success,res.message)
        dual=[[k,str(F(float(-m)).limit_denominator(100000))] for k,m in enumerate(res.ineqlin.marginals) if abs(m)>1e-9]
        return res.fun+target.get(0,0),dual
    return solve

def verify(rows,goal,proof):
    factors=[(F(w),k) for k,w in proof]
    check(all(w>=0 and 0<=k<len(rows) for w,k in factors),'invalid multiplier')
    check(lin(*[(w,rows[k]) for w,k in factors])==goal,'coefficient mismatch')

def main():
    generate=sys.argv[1:]==['--generate']
    path=Path(__file__).with_name('duals.json')
    sols={} if generate else json.loads(path.read_text())
    p=graphs(6)
    check(p==graphs(7),'unexpected restricted graph family')
    count=0
    for pre in sorted(p):
        rows,n,H=model(p[pre])
        if generate:
            solve=searcher(rows,n)
        for name,t in targets(pre,H):
            key=str(pre)+' '+name
            if generate:
                _,sols[key]=solve(t)
            verify(rows,t,sols[key])
            count+=1
        print(pre,n,'variables',len(rows),'inequalities, 16 exact certificates')
    check(count==len(sols)==48,'missing proof')
    for bad in [sols[key][1:], [[sols[key][0][0],'-1']]+sols[key][1:]]:
        try:
            verify(rows,t,bad)
        except ValueError:
            continue
        raise ValueError('mutant accepted')
    print('48 identities exact. Deleted term and negative multiplier rejected.')
    if generate:
        r,n,h=model(p[pre],False)
        name,goal=list(targets(pre,h))[4]
        value,_=searcher(r,n)(goal)
        print('Relaxation with separate histories, minimum of',name.split('>')[0],round(1+value,6))
        check(value<-.01,'missing dependence on shared prefix')
        path.write_text(json.dumps(sols,indent=None,sort_keys=True)+'\n')

if __name__=='__main__':
    main()

