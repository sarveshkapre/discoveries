"""Plant valid partial orbits and recover them through the residue constraints."""
from collections import Counter,defaultdict
from itertools import combinations
from random import Random
from sixfold_residues import avoid,linear_problem,reduce_system
from sixfold_skeleton import group,orbit,pairs


def mask_pair_orbits(words):
    return {p for word in words for p in pairs(orbit(word))}


def coordinate_signature(word):
    counts=[0]*10
    signs=[0]*9
    for x in word:
        counts[x//6]+=1
        if x<54:
            signs[x//6]+=1 if x%2==0 else -1
    return counts,signs


def planted(seed):
    rng=Random(seed)
    rows=[];covered=set()
    while len(rows)<4:
        word=tuple(sorted(rng.sample(range(57),6)))
        if len(set(map(group,word)))!=6:continue
        development=orbit(word)
        candidates=pairs(development)
        if len(development)!=6 or len(candidates)!=90 or not candidates.isdisjoint(covered):continue
        covered.update(candidates);rows.append(word)
    return rows


def check(rows):
    masks=mask_pair_orbits(rows)
    bins=defaultdict(list)
    inside=Counter()
    for word in rows:
        for x,y in combinations(word,2):
            i,j=x//6,y//6
            if i==j:
                inside[i,(y-x)%2]+=1
            else:
                bins[i,j,(y-x)%2 if j<9 else -1].append((y-x)%3)
    assert all(len(set(v))==len(v) for v in bins.values())
    counts,signs=zip(*(coordinate_signature(row) for row in rows))
    slots,equations,inequalities=linear_problem(counts,signs,bins)
    reduced=reduce_system(equations,inequalities)
    assert reduced is not None
    free,pivots,clauses=reduced
    status,_,vals=avoid(clauses,len(free),100000)
    assert status=='witness'
    z=[0]*75
    for i,value in zip(free,vals):z[i]=value
    for i,eq in pivots.items():z[i]=(-eq[-1]-sum(eq[k]*z[k] for k in free))%3
    result=[]
    for row in slots:
        word=[]
        for layer,p,i in row:
            value=z[i] if i!=-1 else 0
            phase=value if p<0 or value%2==p else value+3
            word.append(6*layer+phase)
        result.append(tuple(sorted(word)))
    assert mask_pair_orbits(result)==masks
    return inside, any(54<=x for b in rows for x in b)


if __name__=='__main__':
    counts=Counter();short=False
    for seed in range(100):
        inside,meets=check(planted(seed))
        counts.update(p for _,p in inside)
        short|=meets
    assert 0 in counts and 1 in counts and short
    print('100 planted four-orbit instances recovered all 360 prescribed point pairs each')
