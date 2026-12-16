"""Latin square completion with real and integral entries. Indices start at zero."""
from itertools import combinations, permutations
from collections import Counter
from math import factorial
import json

def squares(n):
    rows=list(permutations(range(n)))
    allowed=[]
    for r in rows:
        allowed.append(sum(1<<i for i,s in enumerate(rows) if all(x!=y for x,y in zip(r,s))))
    def extend(a,choices):
        if len(a)==n*n:
            yield a
        else:
            b=choices
            while choices:
                i=(choices&-choices).bit_length()-1
                choices&=choices-1
                yield from extend(a+rows[i],b & allowed[i])
    all_rows=(1<<len(rows))-1
    yield from extend((),all_rows)

def index(n):
    # For every clue record all ordinary completions as a bit vector.
    cnt=0
    reduced=[]
    target=tuple(range(n))
    buffers=[[bytearray() for _ in target] for _ in range(n*n)]
    for a in squares(n):
        if cnt%8==0:
            for row in buffers:
                for b in row:b.append(0)
        for i,y in enumerate(a):buffers[i][y][-1]|=1<<(cnt%8)
        cnt+=1
        if a[:n]==target==a[::n]:reduced.append(a)
    assert cnt==[0,1,2,12,576,161280][n]
    assert len(reduced)*factorial(n)*factorial(n-1)==cnt
    return reduced,[[int.from_bytes(b,'little') for b in row] for row in buffers],(1<<cnt)-1

def propagate(n,a,clues):
    # Each triple is a variable. Each constraint requires its variables to sum to 1.
    def groups(i,t):
        return (i,n*n+n*(i//n)+t,2*n*n+n*(i%n)+t)
    variables={(i,t):groups(i,t) for i in range(n*n) for t in range(n)}
    fixed=set(clues)
    while True:
        claimed={g for i in fixed for g in variables[i,a[i]]}
        alive={v:h for v,h in variables.items() if all(g not in claimed for g in h)}
        count=Counter(g for h in alive.values() for g in h)
        singles={v for v,h in alive.items() if any(count[g]==1 for g in h)}
        if not singles:return alive
        for i,t in singles:
            assert a[i]==t
            fixed.add(i)

def small(n):
    reduced,table,all_maps=index(n)
    h=Counter()
    for a in reduced:
        v=[table[i][y] for i,y in enumerate(a)]
        counts=[all_maps]
        for t in v:counts.extend([x&t for x in counts])
        assert len(counts)==1<<(n*n)
        for mask,matches in enumerate(counts):
            assert matches
            if matches&(matches-1):continue
            h['unique']+=1
            S=[i for i in range(n*n) if mask>>i&1]
            if any(counts[mask^(1<<i)]==matches for i in S):continue
            h['minimal']+=1
            assert not propagate(n,a,S)
            h['forced']+=1
    return dict(n=n,reduced=len(reduced),patterns=len(reduced)<<(n*n),**h)

def half(alive):
    # Look for exactly two distinct half-units at each unforced cell.
    groups={g:set() for row in alive.values() for g in row}
    for var,row in alive.items():
        for g in row:groups[g].add(var)
    def dfs(yes,no):
        cost=10**6
        branch=None
        for g in sorted(groups):
            pool=groups[g]
            take=2-len(pool&yes)
            free=pool-(yes|no)
            if not 0<=take<=len(free):return None
            if not free:continue
            c=1 if take in (0,len(free)) else len(free) if take==1 else len(free)*(len(free)-1)//2
            if c<cost:
                cost=c
                branch=free,take
                if c==1:break
        if branch is None:return yes
        free,take=branch
        for choice in combinations(sorted(free),take):
            w=set(choice)
            result=dfs(yes|w,no|(free-w))
            if result is not None:return result
    return dfs(set(),set())

def count(all_maps,v,indices):
    b=all_maps
    for i in indices:b&=v[i]
    return bin(b).count('1')

def discover():
    from random import Random
    rng=Random(753145)
    reduced,table,all_maps=index(5)
    for attempt in range(20000):
        a=rng.choice(reduced)
        v=[table[i][y] for i,y in enumerate(a)]
        S=list(range(25))
        for i in rng.sample(S,25):
            b=all_maps
            for j in S:
                if i!=j:b&=v[j]
            if b&(b-1)==0:S.remove(i)
            if len(S)<8:break
        if len(S)!=8:continue
        alive=propagate(5,a,S)
        if len({i for i,t in alive})!=13:continue
        solution=half(alive)
        if solution is None:continue
        cells=[sorted(t for j,t in solution if j==i) or [y,y] for i,y in enumerate(a)]
        return dict(latin=a,clues=S,twice=cells)
    raise AssertionError('search incomplete')


def run():
    from pathlib import Path
    data=json.loads(Path(__file__).with_name('latin5.json').read_text())
    a=tuple(data['latin'])
    S=data['clues'];cells=data['twice']
    red,table,full=index(5)
    assert a in red and len(S)==len(set(S))==8 and set(S)<=set(range(25))
    v=[table[i][y] for i,y in enumerate(a)]
    assert count(full,v,S)==1
    alt=[count(full,v,set(S)-{i}) for i in S]
    assert min(alt)>1
    assert len(cells)==25 and all(len(c)==2 for c in cells)
    assert all(cells[i]==[a[i]]*2 for i in S)
    for t in range(5):
        for group in [cells[5*t:5*t+5],cells[t::5]]:
            assert sorted(x for c in group for x in c)==[0,0,1,1,2,2,3,3,4,4]
    change=[i for i,c in enumerate(cells) if c!=[a[i]]*2]
    assert len(change)==13 and all(cells[i][0]!=cells[i][1] for i in change)
    return dict(small=[small(n) for n in range(2,5)],ordinary=1,without_each_clue=alt,changed=change)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(run(),indent=1))
