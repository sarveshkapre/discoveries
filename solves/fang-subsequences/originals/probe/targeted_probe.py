"""Targeted exact binary-word probe of Fang JXM2025 Conjecture 5.7.

Checks existence of a shortest maximizer of length <=ceil(n/2), including ties.
Also tests the stronger hereditary statement that every long subsequence v has
some subsequence u of itself, of length <=ceil(n/2), with occ(w,u)>=occ(w,v).
The latter is a sufficient route, not the published conjecture.

No exhaustive coverage claim; no already-proved periodic family is counted as
new mathematics. All multiplicities use integer DP over distinct subsequences.
"""
from pathlib import Path
from time import process_time
from fractions import Fraction
import json,random
OUT=Path(__file__).resolve().parent
start=process_time();budget=70.0;state_cap=240000
seen=set();records=[];skipped=[];failures=[];hereditary_failures=[]
rng=random.Random(26112657)

def canonical(w):
 comp=w.translate(str.maketrans('01','10'))
 return min(w,w[::-1],comp,comp[::-1])
def decode(x):return bin(x)[3:]

def counts(w):
 d={1:1}
 for pos,x in enumerate(w):
  bit=int(x)
  for code,count in list(d.items()):
   key=(code<<1)|bit;d[key]=d.get(key,0)+count
  if len(d)>state_cap:return None,pos+1,len(d)
 return d,len(w),len(d)

def check(w,track,hereditary=True):
 w=canonical(w)
 if w in seen:return
 seen.add(w);d,pos,states=counts(w)
 if d is None:
  skipped.append({'word':w,'length':len(w),'processed_prefix':pos,'states':states});return
 n=len(w);h=(n+1)//2;F=[0]*(n+1);witness=[None]*(n+1);bylen=[[] for _ in range(n+1)]
 for v,ct in d.items():
  ell=v.bit_length()-1;bylen[ell].append(v)
  if ct>F[ell]:F[ell]=ct;witness[ell]=v
 short=max(F[:h+1]);long=max(F[h+1:],default=0);maximum=max(short,long)
 mode_min=F.index(maximum);mode_max=max(i for i,x in enumerate(F) if x==maximum)
 record={'word':w,'length':n,'track':track,'distinct_subsequences_including_empty':states,
 'max_count_by_length':F,'short_maximum':short,'long_maximum':long,
 'shortest_mode_length':mode_min,'longest_mode_length':mode_max,
 'a_shortest_mode':decode(witness[mode_min]),'gap_long_minus_short':long-short,
 'long_short_ratio':float(Fraction(long,short))}
 if long>short:
  failures.append(record);save();raise RuntimeError('Published conjecture counterexample candidate: '+str(record))
 if hereditary and not hereditary_failures:
  best={1:1}
  for ell in range(1,n+1):
   for v in bylen[ell]:
    score=d[v] if ell<=h else 0
    for p in range(ell):
     u=((v>>(p+1))<<p)|(v&((1<<p)-1))
     score=max(score,best[u])
    best[v]=score
    if ell>h and score<d[v]:
     hereditary_failures.append({'word':w,'length':n,'cutoff':h,'long_pattern':decode(v),
      'long_pattern_count':d[v],'best_short_descendant_count':score,
      'global_short_maximum':short,'global_short_witness':decode(witness[F.index(short)]),
      'note':'Counterexample only to stronger hereditary shortening; published conjecture still passes.'})
     break
   if hereditary_failures:break
 records.append(record)

def runword(lengths):return ''.join(str(i%2)*s for i,s in enumerate(lengths))
def save():
 (OUT/'targeted_probe_results.json').write_text(json.dumps({'target':'Fang final JXM2025 Conjecture 5.7, binary scope',
 'cpu_seconds':process_time()-start,'completed_words_modulo_reversal_complement':len(records),
 'failed_conjecture':failures,'failed_hereditary_strengthening':hereditary_failures,
 'records':records,'skipped_due_to_state_cap':skipped,
 'limitations':'Targeted finite probe only; no universal result and no exhaustive length cutoff. A long tied maximizer is not a failure.'},indent=2)+'\n')

def main():
 # These are calibration examples whose periodic structure is treated in the
 # source paper, not a claim of new verification coverage or new mathematics.
 for w in ['010101','000111','00110011','01'*6,'000111'*3]:check(w,'source-structure calibration')
 # Uneven run lengths and junctions between near-periodic blocks are the
 # actual target, to disrupt the special structure of the solved families.
 for _ in range(140):
  if process_time()-start>budget:break
  run_count=rng.choice((3,4,5,6,7,8,9,10))
  runs=[rng.choice((1,1,2,2,3,3,4,5)) for _ in range(run_count)]
  if sum(runs)<13:runs[rng.randrange(run_count)]+=rng.choice((3,5,7))
  w=runword(runs)
  if len(w)>38:continue
  check(w,'irregular run-length family')
 # Hill climb the long/short count ratio; ties are retained and explicitly
 # accepted. Mutating run boundaries tests whether a tie can become a strict
 # long-only maximum.
 seeds=sorted([r for r in records if r['length']>=13],key=lambda r:r['long_short_ratio'],reverse=True)[:10]
 for seed in seeds:
  w=seed['word']
  for _ in range(18):
   if process_time()-start>budget:break
   pos=rng.randrange(len(w));op=rng.randrange(3)
   if op==0:z=w[:pos]+str(1-int(w[pos]))+w[pos+1:]
   elif op==1 and len(w)<32:z=w[:pos]+w[pos]+w[pos:]
   elif len(w)>13:z=w[:pos]+w[pos+1:]
   else:continue
   before=len(records);check(z,'tie-boundary local mutation')
   if len(records)>before:
    new=records[-1]
    if new['long_short_ratio']>=seed['long_short_ratio'] or rng.random()<.12:w=z;seed=new
  save()
  if process_time()-start>budget:break
 save();print(json.dumps({'complete':len(records),'skipped':len(skipped),'counterexamples':len(failures),'hereditary_counterexamples':hereditary_failures,'cpu_seconds':process_time()-start}))
if __name__=='__main__':main()
