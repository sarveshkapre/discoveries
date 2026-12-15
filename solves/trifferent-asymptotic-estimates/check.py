"""Run after compiling and executing both C++ exact enumerators. No third-party packages needed."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
assert __debug__, "Keep assertions enabled."
rows=[tuple(map(int,l.split())) for l in (p/'verified_blocks.txt').read_text().splitlines()]
expected={(k,n) for k in range(1,5) for n in range(k,(11 if k==4 else (3**k-1)//2)+1)}
assert {(k,n) for k,n,b,s in rows}==expected
for k,n,b,s in rows:
    assert s==comb((3**k-1)//2-k,n-k)
    assert b*b*9**n>=5**n*3**(4*k),(k,n,b)
assert len(rows)==len(expected)
saved=(p/'rank_enum.txt').read_text().splitlines()
if len(sys.argv)!=3:
    raise SystemExit("Use python3 -IB check.py bitsets.out ranks.out")
assert [list(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines()]==[list(r) for r in rows]
ranks=Path(sys.argv[2]).read_text().splitlines()
assert [l.split()[:3]+l.split()[4:] for l in ranks]==[l.split()[:3]+l.split()[4:] for l in saved]
assert len(ranks)==len({(k,n) for k,n in expected if k>=3})
seen=set()
for l in ranks:
    parts=l.split()
    k,n,b=map(int,parts[:3])
    assert k>=3 and (k,n) not in seen
    seen.add((k,n))
    assert (k,n,b,int(parts[5])) in rows
    cols=[tuple(map(int,v)) for v in parts[-1].strip(',').split(',')]
    assert len(set(cols))==len(cols)==n
    assert all(len(x)==k and set(x)<={0,1,2} and next(j for j in x if j)==1 for x in cols)
    assert all(tuple(int(i==j) for i in range(k)) in cols for j in range(k))
    words=[tuple(sum(v*w for v,w in zip(a,x))%3 for x in cols) for a in product(range(3),repeat=k)]
    assert b==sum(not any(u and v and u!=v for u,v in zip(x,y)) for x in words for y in words)
assert seen=={(k,n) for k,n in expected if k>=3}
for k,n in [(1,2),(2,5),(3,14),(4,12)]:
    b=3**(k+1)-2
    assert b*b*9**n>=5**n*3**(4*k)
for d in (2,3):
    assert ((1+6*F(3,7)**d)/9)**2>=F(5,9)**(2*d+1)
assert F(1,81)>=F(5,9)**9
assert F(7,9)**2>F(5,9)
# Independent direct enumeration of bad differences versus the graph formula.
checks=0
for k in range(1,5):
    edges=list(combinations(range(k),2)); vals=list(product(range(3),repeat=k))
    for mask in range(1<<len(edges)):
        E=[e for i,e in enumerate(edges) if mask>>i&1]
        # pair of differences a,b: bad iff no coordinate has {0,a_i,b_i}={0,1,2}
        G=[tuple(int(i==j) for i in range(k)) for j in range(k)]
        for i,j in E:
            for sign in (1,2):G.append(tuple(1 if t==i else sign if t==j else 0 for t in range(k)))
        words=[tuple(sum(a[i]*g[i] for i in range(k))%3 for g in G) for a in vals]
        B=sum(not any(x and y and x!=y for x,y in zip(a,b)) for a in words for b in words)
        Z=0
        for mask2 in range(1<<k):
            S={i for i in range(k) if mask2>>i&1}; unseen=set(S); c=0
            while unseen:
                c+=1; stack=[unseen.pop()]
                while stack:
                    u=stack.pop()
                    for i,j in E:
                        v=j if i==u else i if j==u else -1
                        if v in unseen:unseen.remove(v);stack.append(v)
            Z+=2**len(S)*3**c
        assert B==Z
        assert B*B*9**(k+2*len(E))>=5**(k+2*len(E))*3**(4*k)
        checks+=1
print('Exact enumeration verified:',sum(s for k,n,b,s in rows),'projective subsets')
print('Graph formula verified directly on',checks,'labeled graphs')
print('All exact integer comparisons passed')
