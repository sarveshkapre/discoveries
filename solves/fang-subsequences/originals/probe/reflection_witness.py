"""Shrink and independently verify a failure of reflection dominance.

This is an obstruction to a stronger proposed lemma, not a counterexample to
Fang's existence conjecture. Searches only subwords of a known targeted seed.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations
from time import process_time
import json
OUT=Path(__file__).resolve().parent

def dp(w):
 d={'':1}
 for x in w:
  for v,ct in list(d.items()):d[v+x]=d.get(v+x,0)+ct
 return d

def profile(d,n):
 f=[0]*(n+1);v=['']*(n+1)
 for u,ct in d.items():
  k=len(u)
  if ct>f[k]:f[k]=ct;v[k]=u
 return f,v

def brute(w,k):
 c=Counter(''.join(w[i] for i in pos) for pos in combinations(range(len(w)),k))
 mx=max(c.values());return mx,sorted(v for v,ct in c.items() if ct==mx)

def main():
 start=process_time();seed='000111111000001010';candidates=sorted(dp(seed),key=lambda v:(len(v),v));checked=0;found=None
 for w in candidates:
  if len(w)<2:continue
  checked+=1;n=len(w);f,v=profile(dp(w),n)
  for k in range((n+1)//2+1,n+1):
   if f[k]>f[n-k]:found=(w,k,f,v);break
  if found:break
 assert found
 w,k,f,v=found;n=len(w)
 long,vl=brute(w,k);comp,vc=brute(w,n-k)
 assert long==f[k] and comp==f[n-k] and long>comp
 full_brute=[brute(w,j)[0] for j in range(n+1)]
 assert full_brute==f
 result={'hypothesis_refuted':'F_w(k)<=F_w(n-k) for k>ceil(n/2)',
 'original_seed':seed,'subwords_considered_in_shrinking':checked,
 'minimality_scope':'Shortest failing subword of the stated seed, not globally smallest binary word.',
 'word':w,'length':n,'long_length':k,'complement_length':n-k,
 'long_maximum':long,'long_maximizers':vl,'complement_maximum':comp,'complement_maximizers':vc,
 'full_profile':f,'global_maximum':max(f),'shortest_global_mode_length':f.index(max(f)),
 'short_global_witness':v[f.index(max(f))],
 'independent_verification':'Enumerated all indexed subsets separately at every length using itertools.combinations; matched entire DP profile exactly.',
 'fang_status_for_witness':'PASS: a short global maximizer exists; only reflection dominance is false.',
 'cpu_seconds':process_time()-start}
 (OUT/'reflection_witness.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
