"""Count endpoint resources before the closing two shares, over every public prefix."""
from collections import Counter,defaultdict
from itertools import combinations,permutations
from c7 import next_share,pad


def run():
    summary=defaultdict(set)
    seen={():()}
    skipped=set()
    for p in permutations(range(7)):
        graph={frozenset((p[i-1],p[i])) for i in range(7)}
        h=()
        for i in range(5):
            prev=h
            h+=sum(1<<u for u in range(i) if {u,i} in graph),
            if prev in skipped:break
            if h in seen:continue
            X=seen[h]=seen[prev]+(next_share(h,seen[prev]),)
            label=defaultdict(set)
            for a,share in enumerate(X):
                for row in share:label[pad(row)].add(a)
            counts=Counter(frozenset(s) for s in label.values())
            def count(*v):return counts[frozenset(v)]
            def adj(a):return {b for b in range(i+1) if {a,b} in graph}
            groups=[]
            remaining=set(range(i+1))
            while remaining:
                g={min(remaining)}
                for _ in range(i):g.update(set().union(*(adj(u) for u in g)))
                remaining-=g
                groups.append(sorted(a for a in g if len(adj(a))<2))
                groups[-1]=(len(g),groups[-1])
            shape=''.join(map(str,sorted((k for k,L in groups),reverse=True)))
            for (_,L),(_,R) in combinations(groups,2):
                assert all(count(a,b)==1 for a in L for b in R)
            for k,L in groups:
                for a in L:
                    private=count(a)
                    incident=count(a,*adj(a)) if k>1 else 0
                    summary[shape,k].add((private,incident))
                    if shape=='5':assert private>=1 and private+incident>=4
                    if shape=='41':assert private+incident>=3
                    if shape=='32':
                        if k==3:assert private+incident>=3
                        if k==2:
                            assert incident==4 and sum(count(v)==0 for v in L)<=1
                            if not private:
                                m,=[v for v in range(5) if len(adj(v))==2]
                                assert count(a,m)==1
                    if shape=='22':
                        assert (private,incident)==(1,4)
                        skipped.add(h)
    assert len(skipped)==3
    for key in sorted(summary,key=lambda k:(sum(map(int,k[0])),k)):
        print(*key,sorted(summary[key]))
    print('prefixes inspected',len(seen)-1,'matching prefixes',len(skipped))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    run()
