"""Checks specific to the manuscript. Uses only the standard library and the supplied dealer."""
from itertools import combinations, permutations
from collections import defaultdict
from c7 import next_share

# Section 4, bounds at each endpoint by shape and component size.
bounds = {
 (1,):{1:(7,0)}, (1,1):{1:(6,0)}, (1,1,1):{1:(5,0)},
 (2,):{2:(3,4)}, (2,1):{2:(2,4),1:(5,0)}, (2,1,1):{2:(1,4),1:(4,0)},
 (3,):{3:(3,2)}, (4,):{4:(2,2)}, (3,1):{3:(2,2),1:(4,0)},
 (2,2):{2:(1,4)}, (5,):{5:(1,2)}, (4,1):{4:(1,2),1:(3,0)},
 (3,2):{3:(1,2),2:(0,4)}}
hists={}
transitions=set()
states=set()
samples=0
byshape=defaultdict(set)
for p in permutations(range(7)):
    # p contains arrivals in cyclic order, indexed from zero
    adj={u:{p[i-1],p[(i+1)%7]} for i,u in enumerate(p)}
    h=()
    rows=()
    for u in range(5):
        h+=(sum(1<<v for v in adj[u] if v<u),)
        if h in hists:
            shape,rows=hists[h]
            if shape==(2,2):break
            continue
        rows+=(next_share(h,rows),)
        # Split at gaps between arrived and unseen vertices.
        runs=[]
        for j,v in enumerate(p):
            if v>u or p[j-1]<=u:continue
            r=[]
            while p[j%7]<=u:
                r.append(p[j%7])
                j+=1
            runs.append(r)
        shape=tuple(sorted(map(len,runs),reverse=True))
        states.add(shape)
        hists[h]=shape,rows
        if u==4: transitions.add((hists[h[:-1]][0],shape))
        holders=defaultdict(set)
        for i,ri in enumerate(rows):
            for row in ri:
                lab,=[j for j,x in enumerate(row) if j>=4 and x]
                assert row[lab]==1
                holders[lab].add(i)
        def count(*args):return sum(s==set(args) for s in holders.values())
        for a,b in combinations(runs,2):
            for v in (a[0],a[-1]):
                for w in (b[0],b[-1]):assert count(v,w)==1
        for run in runs:
            for seq in (run,run[::-1]):
                v=seq[0]
                f=count(v)
                g=count(v,seq[1]) if len(seq)>1 else 0
                byshape[shape,len(run)].add((f,g))
                a,b=bounds[shape][len(run)]
                assert f>=a and g>=b
                if shape==(5,):assert f+g>=4
                if shape==(3,2) and len(run)==2 and f==0:
                    m,=[r[1] for r in runs if len(r)==3]
                    assert count(v,m)==1 and count(seq[1])>=1
                    samples+=1
        if shape==(2,2):break
assert states==set(bounds) and len(hists)==169 and samples>0
assert transitions=={(i,j) for i in [(4,),(3,1),(2,1,1)] for j in [(5,),(4,1),(3,2)]
                     if (i,j) not in [((4,),(3,2)),((2,1,1),(5,))]}
print('All 169 prefixes through the switch or arrival five passed. Figure 5 has exactly seven transitions.')
for key,values in sorted(byshape.items()):print(key,sorted(values))
print('Histories with a depleted endpoint and a spare middle pad:',samples)
# Figures 1 and 2 use ordinary one-based arrival numbers.
cycle='BAFCDEG'
edges={frozenset((a,b)) for a,b in zip(cycle,cycle[1:]+cycle[:1])}
def free(group):return all(not pair<=set(group) for pair in edges)
assert free("ACG")
assert {''.join(c) for c in combinations('ABCDEFG',3) if free(c)}==set('ACE BCE ACG ADG BDF BEF DFG'.split())
assert [v for v in "ABCDE" if free(v+"FG")]==['D']
# The precise polynomial and the two witnessed coordinates on pages 2 and 9.
X=()
h=()
for v in 'ABCDEFG':
    h+=(sum(1<<(ord(i)-65) for i in cycle if i<v and frozenset((i,v)) in edges),)
    X+=(next_share(h,X),)
def view(coeff,u,w):
    vector=list(coeff)+[0]*49
    vector[5],vector[15]=u,w
    def value(i,j):
        return sum(a*b for a,b in zip(X[i-1][j-1],vector))%67
    return [value(*ij) for ij in [(1,2),(2,2),(2,5),(3,2),(6,3),(7,2)]]
assert view((3,2,1,1),11,17)==[11,40,17,17,40,28]
for m in range(67):
    u,w=(40-m)%67,(m-12)%67
    assert view(((m-26)%67,2,1,1),u,w)==[u,40,w,w,40,28]
print('All seven triples, the printed cubic, and all 67 possible evaluations passed.')


# Section 8 refers to the mixed terms by formula because their positions
# depend on which endpoint came first. Check both orders and both closings.
from c7 import one,pick,add,sub
cases=defaultdict(int)
for first in permutations("ABCD"):
    for final in ("FG","GF"):
        arrival=''.join(first)+'E'+final
        i={v:arrival.index(v) for v in arrival}
        shares=()
        h=()
        for t,v in enumerate(arrival):
            h+=(sum(1<<i[w] for w in arrival[:t] if frozenset((w,v)) in edges),)
            shares+=(next_share(h,shares),)
        a,b,c,d=map(i.get,'ABCD')
        x,y,w=one(shares,a,d),one(shares,b,d),one(shares,b,c)
        U,V=pick(shares,a,b),pick(shares,b,a)
        plus,minus=(add,sub) if a<b else (sub,add)
        terms=(plus(x,U[0]),minus(y,V[0]))
        assert shares[4][:2]==(terms if a<b else terms[::-1])
        assert shares[i['G']][:2]==(minus(y,U[0]),add(w,U[1]))
        cases[a<b,final]+=1
assert len(cases)==4 and set(cases.values())=={12}
print('All 48 role-labelled extension orders pass the mixed-term identities.')

