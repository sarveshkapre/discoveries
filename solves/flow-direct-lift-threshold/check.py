"""Subdivide the chords and check both endpoint flows and the cut obstruction for every possible direct increment."""
from pathlib import Path
import runpy

instance=runpy.run_path(str(Path(__file__).with_name('originals')/'direct_lift_example.py'))['instance']

def verify(k,c):
    n,groups,edges=instance(k,c)
    assert n==2*((k+c-3)//(c-2)+(2*k-c-3)//(k-c-2))
    group_of={v:j for j,g in enumerate(groups) for v in g}
    expanded=edges[:n]
    for v,w,r in edges[n:]:
        fresh=len(group_of)
        assert group_of[v]==group_of[w]
        group_of[fresh]=group_of[v];expanded.extend([(v,fresh,r),(fresh,w,r)])
    assert sum(v<n and w<n for v,w,_ in expanded)==n
    assert len({frozenset((v,w)) for v,w,_ in expanded})==len(expanded)
    for inc in (0,c):
        balance=[0]*len(group_of)
        for e,(v,w,r) in enumerate(expanded):
            value=(r+(inc if e<n else 0))%k
            assert value
            balance[v]+=value;balance[w]-=value
        assert all(flow%k==0 for flow in balance)
    tested=0
    for delta in range(-2*k+2,2*k-1):
        if delta%k!=c:continue
        cut=0 if delta>0 else 1
        possible_balances={0}
        for v,w,r in expanded:
            sign=int(group_of[v]==cut)-int(group_of[w]==cut)
            if not sign:continue
            candidates=[before for before in (r,r-k) if 1<=abs(before+delta)<k]
            possible_balances={b+sign*before for b in possible_balances for before in candidates}
        assert 0 not in possible_balances,(k,c,delta,cut)
        tested+=1
    return tested

if __name__=='__main__':
    counts=[verify(k,c) for k in range(6,71) for c in range(3,k-2)]
    print(f'{len(counts)} induced-cycle witnesses checked at the exact threshold, including {sum(counts)} possible integer increments and both modular endpoint flows.')
