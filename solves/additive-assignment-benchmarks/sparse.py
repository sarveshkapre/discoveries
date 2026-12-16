"""Check a lower bound and generate minimal pair-separating panels. Run with standard Python."""
import itertools,json,math
from collections import Counter
from collections import defaultdict,deque

def shortest_cycle(rows):
    graph=defaultdict(list)
    for q,c,positive in rows:
        left=('query',q);right=('context',c)
        a,b=(right,left) if positive else (left,right)
        graph[a].append(b)
    best=None
    for src in list(graph):
        parent={src:None};todo=deque([src])
        while todo:
            u=todo.popleft()
            for v in graph[u]:
                if v==src:
                    path=[u]
                    while path[-1]!=src:path.append(parent[path[-1]])
                    path.reverse();path.append(src)
                    if best is None or len(path)<len(best):best=path
                elif v not in parent:parent[v]=u;todo.append(v)
    return best



def by_query(rows):
    return [[next((a for a,x in enumerate(row) if x==q),None) for q in range(len(row))] for row in rows]

def xor(n):
    differences=set(range(1,n))
    for k in range(2,n+1):
        for rest in itertools.combinations(range(1,n),k-1):
            shifts=(0,)+rest
            if {a^b for a,b in itertools.combinations(shifts,2)}==differences:
                return [[q^s for q in range(n)] for s in shifts]

def panel(n):
    if n in (2,4,8,16):return xor(n)
    if n==3:return [[(q+s)%3 for q in range(3)] for s in range(3)]
    if n==5:return by_query([[1,0,4,-1,-1],[0,1,-1,2,4],[3,-1,-1,4,2],[-1,4,0,-1,1],[-1,2,3,1,-1],[4,-1,1,3,0]])
    if n==6:return [list(map(int,s)) for s in ['012345','103254','240513','534120']]
    raise ValueError(n)

def complete(rows):
    n=len(rows[0]);out=[]
    for row in rows:
        missing=[i for i,x in enumerate(row) if x is None]
        choices=set(range(n))-set(row)
        for perm in itertools.permutations(sorted(choices)):
            v=row.copy()
            for i,x in zip(missing,perm):v[i]=x
            if v not in out:out.append(v);break
        else:raise ValueError('no distinct completion')
    return out

def verify(n,rows):
    k=next(t for t in range(1,n+1) if t*(t-1)>=2*(n-1))
    records=[(c,q,a) for c,row in enumerate(rows) for q,a in enumerate(row) if a is not None]
    counts=Counter(a for c,q,a in records)
    assert all(counts[i]>=k for i in range(n))
    if n!=7:assert len(records)==n*k
    assert all(len({x for x in row if x is not None})==sum(x is not None for x in row) for row in rows)
    completions=complete(rows)
    assert all(set(x)==set(range(n)) for x in completions)
    assert len(set(map(tuple,completions)))==len(rows)
    proofs={}
    for a,b in itertools.combinations(range(n),2):
        binary=[(q,c,x==a) for c,q,x in records if x in (a,b)]
        cycle=shortest_cycle(binary)
        assert cycle and cycle[0]==cycle[-1] and len(set(cycle[:-1]))==len(cycle)-1
        edges=set()
        for q,c,p in binary:
            s,t=('query',q),('context',c)
            edges.add((t,s) if p else (s,t))
        assert all(e in edges for e in zip(cycle,cycle[1:]))
        proofs[f'{a},{b}']=cycle
    return dict(n=n,trials=len(records),lower=n*k,k=k,partial=rows,complete=completions,cycles=proofs,
                cycle_lengths=dict(Counter(len(p)-1 for p in proofs.values())))
def five():
    # Independent of transitive closure and conjugacy: a pair is separable iff some
    # total order of the five queries ranks A above B under all four included maps.
    perms=list(itertools.permutations(range(5)));pairs=list(itertools.combinations(range(5),2))
    inverse=[[p.index(i) for i in range(5)] for p in perms]
    orders=[{q:i for i,q in enumerate(p)} for p in perms]
    masks=[[sum(1<<i for i,o in enumerate(orders) if o[p[a]]>o[p[b]]) for a,b in pairs] for p in inverse]
    histogram=Counter()
    for i,j,k in itertools.combinations(range(1,120),3):
        histogram[sum((w&x&y&z)==0 for w,x,y,z in zip(masks[0],masks[i],masks[j],masks[k]))]+=1
    assert sum(histogram.values())==math.comb(119,3) and max(histogram)==8
    return histogram
def run(extra,require_all=False):
    n=7;k=4;core={(i,i):0 for i in range(4)}
    for a,(i,j) in enumerate(itertools.combinations(range(4),2),1):core[i,j]=core[j,i]=a
    base={a:frozenset(p for p,b in core.items() if a==b) for a in range(n)}
    tight=[i for i in range(1,n) if i not in extra]
    def swaps(x):
        return [frozenset(((r,d),(s,c))) for (r,c),(s,d) in itertools.combinations(x,2) if c!=d]
    def independent(x):
        return len({r for r,q in x})==len(x)
    def bound(a,x):
        return independent(x) and len(x)<=4+extra[a]
    def options(a):
        cells=[p for p in itertools.product(range(7),repeat=2) if p not in core]
        ret=[]
        for miss in itertools.combinations(cells,2):
            cand=base[a]|set(miss)
            if not independent(cand) or len({q for r,q in cand})!=4:continue
            seen=set()
            for pairs in swaps(cand):
                values={core[p] for p in pairs if p in core}
                if len(values)>1 or values&seen or a in values:break
                seen|=values
            else:ret.append(cand)
        return ret
    ds={a:options(a) for a in tight};counts=Counter();solution=None
    def larger(chosen):
        forbidden=set.union(set(core),*(set(v) for v in chosen.values()))
        # At most seven rows touch tight labels. Give every occurrence
        # outside the core of every exceptional label a spare row.
        maxrows=7+sum(2+c for c in extra.values())
        allcells=set(itertools.product(range(maxrows),range(n)))
        domains={}
        for a in extra:
            available=allcells-forbidden
            partial={base[a]}
            for t,x in chosen.items():
                obs=[p for p in swaps(x) if p<=available|base[a]]
                partial={v|p for p in obs for v in partial if bound(a,v|p)}
                if not partial:return
            cand=set()
            for v in partial:
                room=[p for p in available-v if all(p[0]!=r for r,q in v)]
                for more in itertools.combinations(room,4+extra[a]-len(v)):
                    y=v|set(more)
                    if independent(y):cand.add(y)
            if not cand:return
            domains[a]=cand
        def coverage(model):
            minimum=int(require_all)
            return len({q for positions in model.values() for _,q in positions})>=minimum
        if len(domains)==1:
            a=next(iter(domains))
            return next(({**chosen,a:x} for x in domains[a] if coverage({**chosen,a:x})),None)
        a,b=domains
        for x in domains[a]:
            for y in domains[b]:
                if x&y:continue
                edges=[(q,r,True) for r,q in x]+[(q,r,False) for r,q in y]
                model={**chosen,a:x,b:y}
                if coverage(model) and shortest_cycle(edges):return model
    def walk(left,chosen):
        nonlocal solution
        counts[len(chosen)]+=1
        if not left:
            v=larger(chosen)
            if v:solution={a:sorted(x) for a,x in v.items()};return True
            return False
        a=min(left,key=lambda i:len(left[i]))
        for x in left[a]:
            swap=swaps(x)
            others={b:[y for y in d if not x&y and any(p<=y for p in swap)] for b,d in left.items() if b!=a}
            if all(others.values()) and walk(others,{**chosen,a:x}):return True
        return False
    walk(ds,{0:base[0]})
    return dict(extra=extra,nodes=counts,witness=solution)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    result={n:verify(n,panel(n)) for n in (2,3,4,5,6,8,16)}
    witnesses={"30":[[0,1,2,3,4,None,None],[1,0,4,5,2,None,None],[2,4,0,6,1,None,None],[3,5,6,0,1,None,None],[6,1,3,2,5,None,None],[1,6,5,4,3,None,None]],"31":[[0,1,2,3,4,5,6],[1,0,4,5,2,3,None],[2,4,0,6,1,None,3],[3,5,6,0,None,1,2],[None,6,5,4,3,2,1]]}
    seven={}
    for key,rows in witnesses.items():
        data=verify(7,rows)
        assert data['trials']==int(key)
        assert len({q for row in rows for q,x in enumerate(row) if x is not None})==(5 if key=='30' else 7)
        seven[key]=data
    proofs=[run({1:0}),run({1:1})]+[run(p,6) for p in [{1:2},{1:1,2:1},{1:1,6:1}]]
    assert all(d['witness'] is None for d in proofs)
    print(json.dumps(dict(ordinary=result,five_full=five(),seven=seven,exclusions=proofs)))
