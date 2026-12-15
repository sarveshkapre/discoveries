"""Check the terminal paths and exact attainable sums using the standard library."""
import json,itertools, functools
from pathlib import Path
ROOT=Path(__file__).resolve().parent
D=json.loads((ROOT/'mixed_data.json').read_text())
N=D['base']['n']; E=D['base']['edges']; C=D['cycles']; G=D['groups']
def graph(n, edges):
 a=[set() for _ in range(n)]
 for u,v in edges:
  assert 0<=u<n and 0<=v<n and u!=v and v not in a[u]
  a[u].add(v);a[v].add(u)
 return a
# Independently calculate all simple terminal-path length sets.
def path_lengths(a,s,t):
 def walk(v,seen):
  if v==t:return {len(seen)-1}
  return set().union(*(walk(w,seen|{w}) for w in a[v]-seen))
 return walk(s,{s})
# 7-vertex gadget u,v,w,a,b,c,d = 0..6
h7=[(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
h15=h7+[(u+7,v+7) for u,v in h7]+[(1,8),(2,14),(14,9)]
gadgets={1:(graph(3,[(0,1),(1,2),(0,2)]),(0,1,2)),2:(graph(7,h7),(0,1,2)),3:(graph(15,h15),(14,7,0))}
lengths={}
for typ,(a,ports) in gadgets.items():
 assert all(len(a[v])==(2 if v in ports else 3) for v in range(len(a)))
 for i,j in itertools.combinations(range(3),2):
  p=path_lengths(a,ports[i],ports[j]);assert p==set(range(min(p),max(p)+1));lengths[typ,i,j]=(min(p),max(p))
for typ in (1, 2, 3):
 assert lengths[typ,0,1] == lengths[typ,0,2]
print('verified terminal paths',lengths)
assert N==24
base=json.loads((ROOT/'base.json').read_text())
assert set(tuple(sorted(e)) for e in E)==set(map(tuple,base["edges"]))
a=graph(N,E);assert all(len(x)==3 for x in a)
# every cycle used must be an actual simple base cycle; no need to trust census.
for c in C:
 assert all(0<=v<N for v in c) and len(c)>=3 and len(set(c))==len(c) and all(c[(j+1)%len(c)] in a[v] for j,v in enumerate(c))
assert sorted(v for vs,ss in G for v in vs)==list(range(N))
P=[2**k for k in range(2,(15*N).bit_length())]
def safe(l,r):return not any(l<=p<=r for p in P)
def costs(v,option,neighbors):
 if option==0:return (0,0)
 if option==1:return lengths[1,0,1]
 typ=2 if option<5 else 3
 special=sorted(a[v])[(option-2)%3]
 return lengths[typ,0,1] if special in neighbors else lengths[typ,1,2]
def contrib(c,vs,st):
 lo=hi=0
 for v,o in zip(vs,st):
  if v in c:
   k=c.index(v);p,q=costs(v,o,{c[k-1],c[(k+1)%len(c)]});lo+=p;hi+=q
 return lo,hi
# Check partition and exact admissible states in each block by independent enumeration.
for vs,ss in G:
 assert len(vs) in [1,3]
 if len(vs)==1: expected={(i,) for i in range(8)}
 else:
  assert all(v in a[u] for u,v in itertools.combinations(vs,2))
  expected={st for st in itertools.product(range(8),repeat=3) if safe(*(3+x for x in contrib(vs,vs,st)))}
 assert set(map(tuple,ss))==expected and len(ss)==len(expected)
@functools.lru_cache(None)
def part(c,g):
 vs,ss=G[g];return tuple(contrib(C[c],vs,st) for st in ss)
# Independent exact DP (all pairs, no dominance optimization).
@functools.lru_cache(None)
def possible(c,d):
 if d==len(G):return {(0,0)}
 return {(a+x,b+y) for a,b in set(part(c,d)) for x,y in possible(c,d+1)}
proof=iter(map(int,(ROOT/'mixed_tree.txt').read_text().split()));nodes=leaves=0
@functools.lru_cache(None)
def reject(c,d,lo,hi):
 return all(not safe(lo+x,hi+y) for x,y in possible(c,d))
def visit(history):
 global nodes,leaves
 entry=next(proof);nodes+=1;d=len(history)
 if entry==0:
  assert d<len(G)
  for i in range(len(G[d][1])):visit(history+[i])
 else:
  c=entry-1;assert 0<=c<len(C)
  lo=hi=len(C[c]);leaves+=1
  for j,k in enumerate(history):
   x,y=part(c,j)[k];lo+=x;hi+=y
  assert reject(c,d,lo,hi),(c,history,lo,hi)
visit([]);assert next(proof,None) is None
assert (nodes,leaves)==(42796,37079)
print(f'VERIFIED {nodes} nodes, {leaves} leaves; no mixed expansion survives')
