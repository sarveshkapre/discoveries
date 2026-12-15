"""Rebuild the historical probe, including its one omitted input.
One extra leading bit encodes length and preserves all initial zeros.
"""
from pathlib import Path
from collections import Counter
import json
root=Path(__file__).resolve().parent

def check(w,record=None):
    n=len(w)
    h=(n+1)//2
    D={1:1}
    for c in w:
        b=int(c)
        for v,s in tuple(D.items()):
            u=2*v+b
            D[u]=D.get(u,0)+s
    assert sum(D.values())==2**n
    F=[0]*(n+1)
    down={}
    worst=0
    for v in sorted(D):
        length=v.bit_length()-1
        m=D[v]
        F[length]=max(F[length],m)
        best=m if length<=h else 0
        p=v
        low=0
        for i in range(length):
            p,bit=divmod(p,2)
            u=(p<<i)+low
            best=max(best,down[u])
            low+=bit<<i
        down[v]=best
        worst=max(worst,m-best)
    left,right=max(F[:h+1]),max(F[h+1:])
    if record:
        assert record['length']==n
        assert len(D)==record['distinct_subsequences_including_empty']
        assert F==record['max_count_by_length']
        assert left==record['short_maximum'] and right==record['long_maximum']
        assert F.index(max(F))==record['shortest_mode_length']
        assert n-F[::-1].index(max(F))==record['longest_mode_length']
        assert D[int('1'+record['a_shortest_mode'],2)]==max(F)
        assert right-left==record['gap_long_minus_short']
        assert abs(right/left-record['long_short_ratio'])<1e-12
    return len(D),F,left,right,worst

def main():
    j=json.loads((root/'targeted_probe_results.json').read_text())
    other=json.loads((root/'reflection_check.json').read_text())
    count=ties=0
    bad={}
    for r in j['records']:
        w=r['word']
        m,F,l,h,e=check(w,r)
        assert e==0 and l>=h
        count+=m
        ties+=l==h
        for k in range(len(w)//2+1,len(w)+1):
            if F[k]>F[len(w)-k]:
                bad[w,k]=F
    assert count==3070355 and ties==94
    assert len({r['word'] for r in j['records']})==other['words_checked']==298
    assert bad=={(r['word'],r['k']):r['F'] for r in other['failures']}
    print('298 inputs reproduced,', count, 'states,', ties, 'ties across the cutoff,',len(bad),'reflection failures.')
    for r in j['skipped_due_to_state_cap']:
        m,F,l,h,e=check(r['word'])
        assert m==r['states'] and r['processed_prefix']==len(r['word'])
        print('Extra input',r['word'],'states',m,'short',l,'long',h,'batch deficit',e)
        print('Extra profile',F)
    # A different word already disproves the proposed strengthening.
    z='ababaaabbbabab'.translate(str.maketrans('ab','01'))
    m,F,l,h,e=check(z)
    assert (l,h)==(136,144) and e>=8
    print('Romman binary example has maxima',l,'and',h,'and largest batch deficit',e)

if __name__=='__main__':
    main()
