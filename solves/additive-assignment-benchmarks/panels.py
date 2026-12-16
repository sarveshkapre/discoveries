"""Verify exact budget caps, using guarded inequalities rather than trusting simplex outputs."""
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path
from functools import lru_cache

here = Path(__file__).resolve().parent
from incidence import potentials, powers
V = range(4)
P = list(itertools.permutations(V))
I = {p:i for i,p in enumerate(P)}
pairs = list(itertools.permutations(V,2))
even=sum(1<<i for i,p in enumerate(P) if sum(x>y for j,x in enumerate(p) for y in p[j+1:])%2==0)
all_bits = 2**24-1
def read(file): return json.loads((here/file).read_text())
def entries(mask): return [i for i in range(24) if mask>>i&1]
def move(mask, action): return sum(1<<action[i] for i in entries(mask))
def coord(p): return tuple(int(p[q]==j) for q in V for j in V)
feat = list(map(coord,P))
def diff(i,j): return tuple(y-x for x,y in zip(feat[i],feat[j]))
adj = [{j for j,b in enumerate(P) if sum(x!=y for x,y in zip(a,b))==2} for a in P]
same = defaultdict(set)
for i,j in itertools.permutations(range(24),2): same[diff(i,j)].add((i,j))
def generate_from_trees():
    def trees(root):
        leaves=[v for v in V if v!=root]
        for parents in itertools.product(V, repeat=3):
            parent=dict(zip(leaves,parents));result={}
            for leaf in leaves:
                path=[leaf]
                while path[-1]!=root and parent[path[-1]] not in path:
                    path.append(parent[path[-1]])
                if path[-1]==root:result[leaf]=list(reversed(path))
            if len(result)==3:yield result
    out=set()
    for forest in itertools.product(*(list(trees(root)) for root in V)):
        if any(forest[path[k]][v]!=path[k:] for tree in forest for v,path in tree.items() for k in range(1,len(path)-1)):continue
        wins=[]
        for u,v in pairs:
            path=forest[v][u];p=list(V)
            for a,b in zip(path,path[1:]+path[:1]):p[a]=b
            wins.append(I[tuple(p)])
        out.add(tuple(wins))
    return out
@lru_cache(None)
def mandatory(system):
    order={(0,j) for j in range(1,24)}
    for (q,j),winner in zip(pairs,system):
        order.update((winner,k) for k,p in enumerate(P) if p[q]==j and k!=winner)
    changed=[{(k,j) for k,j in enumerate(p) if k!=j} for p in P]
    order.update((i,j) for i in range(24) for j in range(24) if changed[i]<changed[j])
    while True:
        more={e for i,j in order for e in same[diff(i,j)]}
        edges=defaultdict(set)
        for i,j in order: edges[i].add(j)
        more.update((i,k) for i,j in order for k in edges[j])
        if more<=order:break
        order.update(more)
    assert all(i!=j for i,j in order)
    return order

def possible_by_elimination(mask, order):
    # A most-expensive outstanding vertex can be paid for with two wins only
    # if a more expensive neighboring transposition has already been removed.
    left=set(range(24));removed=set();protected=set(entries(mask))
    while left:
        tips={i for i in left if not any(j in left for j in outgoing(order,i))}
        free={i for i in tips if i not in protected or adj[i]&removed}
        if not free:return False
        left-=free;removed|=free
    return True
def outgoing(order,i):return [j for a,j in order if a==i]

def direct_lower(row):
    w=row['w'];counts=[]
    for p in P:
        for subset in powers(4):
            price=potentials(w,subset,tuple(p[i] for i in subset))
            if price is None:continue
            scores=[[5*w[q][j]+price[j] for j in V] for q in V]
            wins=sum(all(z[p[q]]>z[j] for j in V if j!=p[q]) for q,z in enumerate(scores))
            assert wins==len(subset)
            counts.append(wins);break
    assert counts==row['counts']
    return sum(counts[i] for i in entries(row['mask']))

def four_maps(mask,lb):
    from latin import index,count
    red,table,full=index(4)
    a=sum((P[i] for i in entries(mask)),())
    assert len(a)==16
    v=[table[i][y] for i,y in enumerate(a)]
    assert count(full,v,range(16))==1
    # Smaller fixed sets cannot force uniqueness either.
    for clues in itertools.combinations(range(16),16-lb-1):
        assert count(full,v,clues)>=2

def star(system):
    # Read off all direct shortest paths from the forced transpositions.
    direct={(i,j) for (i,j),v in zip(pairs,system) if P[v][j]==i}
    assert any(direct=={(i,j) for i,j in pairs if a in [i,j]} for a in V)
    # The remaining parity argument appears in the paper.

def compute():
    systems=sorted(generate_from_trees())
    assert len(systems)==3243
    data=read('costs.json')
    lower=data['classes']
    hard={tuple(map(int,k.split(','))):v for k,v in data['contradictions'].items()}
    checked=set();caps={};classes=[];stars=set()
    actions=set()
    for g,h in itertools.product(P,P):
        for transpose in [False,True]:
            act=[]
            for p in P:
                f=tuple(p.index(j) for j in V) if transpose else p
                act.append(I[tuple(g[f[h[q]]] for q in V)])
            actions.add(tuple(act))
    relabel=[tuple(I[tuple(g[j] for j in p)] for p in P) for g in P]
    compact={};ordered=[(i,1|sum(1<<k for k in set(s))) for i,s in enumerate(systems)]
    for row in lower:
        mask=row['mask'];budget=mask.bit_count()
        lb=direct_lower(row);assert lb==row['lower']
        orbit={move(mask,a) for a in actions};assert len(orbit)==row['orbit']
        if budget==4:
            four_maps(mask,lb)
        elif budget==24:assert lb==58
        else:
            for m in set(move(mask,a) for a in relabel):
                for idx,three in ordered:
                    if three.bit_count()>10:continue
                    raw=2*budget+(m&three).bit_count()+(m&1)
                    raw=min(raw,58-(24-budget))
                    if raw<=lb:continue
                    assert raw==lb+1
                    assert 2*budget+(m&three).bit_count()+(m&1)==lb+1
                    if budget==12:
                        assert lb==31 and m==even and (three&1)==1
                        star(systems[idx])
                        stars.add(idx)
                        continue
                    order=mandatory(systems[idx])
                    if not possible_by_elimination(m,order):continue
                    key=systems[idx]
                    cert=[tuple(e) for e in hard[key]]
                    assert len(cert)==4 and set(cert)<=order
                    assert all(sum(diff(i,j)[z] for i,j in cert)==0 for z in range(16))
                    checked.add(key)
        assert not (set(caps)&orbit)
        caps.update({m:lb for m in orbit})
        classes.append(dict(budget=budget,mask=mask,orbit=len(orbit),cap=lb))
    assert set(hard)==checked and len(checked)==4 and len(stars)==4
    groups=[[i for i,p in enumerate(P) if p[0]==j] for j in V]
    for k in range(1,7):
        designs=set()
        for blocks in itertools.product(*(itertools.combinations(g,k) for g in groups)):
            ids=sum(blocks,())
            if all(sum(P[i][q]==j for i in ids)==k for q in [1,2,3] for j in [0,1,2]):
                designs.add(sum(1<<i for i in ids))
        assert designs=={m for m in caps if m.bit_count()==4*k}
        compact[k*16]=dict(Counter(caps[m] for m in designs))
    assert len(caps)==1199
    return dict(histograms=compact,classes=classes,impossible=len(checked),stars=len(stars),nested=nest(caps))

def nest(caps):
    # The normal Klein four subgroup consists of identity and all three disjoint double swaps.
    K=[p for p in P if p==P[0] or all(p[i]!=i and p[p[i]]==i for i in range(4))]
    assert len(K)==4
    atoms=sorted({sum(1<<P.index(tuple(g[j] for j in h)) for h in K) for g in P})
    assert len(atoms)==6 and sum(atoms)==2**24-1
    even=sum(1<<i for i,p in enumerate(P) if sum(x>y for j,x in enumerate(p) for y in p[j+1:])%2==0)
    parity={a:int(bool(a&even)) for a in atoms}
    assert all((a&even) in [0,a] for a in atoms)
    best=[11,21,31,41,50,58]
    for b,v in enumerate(best,1):
        target={m for m,x in caps.items() if m.bit_count()==b*4 and x==v}
        theory={sum(cs) for cs in itertools.combinations(atoms,b) if
            (b!=2 or sum(parity[c] for c in cs)==1) and (b!=3 or sum(parity[c] for c in cs) in [0,3])}
        assert target==theory
    small=[m for m,x in caps.items() if x==21 and m.bit_count()==8]
    large=[m for m,x in caps.items() if x==31 and m.bit_count()==12]
    assert {(a&b).bit_count() for a in small for b in large}=={4}
    paths={}
    for order in itertools.permutations(atoms):
        masks=[sum(order[:i]) for i in range(1,7)]
        regret=tuple(caps[m]-v for m,v in zip(masks,best))
        if sum(regret)==1:paths.setdefault(regret,masks)
    assert len(paths)==2
    out=dict(klein=K,atoms=atoms,even=even,small_and_large_overlap_maps=4,
        best=best,optimal_nested_choices=[dict(regret=r,masks=v,actual_caps=[caps[m] for m in v]) for r,v in paths.items()])

    return out

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(compute(),indent=1))
