"""Check coverage by expanding retained jobs. Never call the minimization routine."""
from collections import defaultdict
from itertools import permutations
from math import gcd

def check(kind,rows):
    # Recover arithmetic via coordinates, supplied in decreasing significance.
    mod=(12,53) if kind==0 else (3,2,2,53)
    def components(v):
        out=[]
        for q in reversed(mod):
            v,r=divmod(v,q)
            out.append(r)
        assert v==0
        return tuple(reversed(out))
    def encode(v):
        s=0
        for x,q in zip(v,mod):s=q*s+x%q
        return s
    el=list(range(636))
    comp=list(map(components,el))
    assert list(map(encode,comp))==el
    diff=[[encode([a-b for a,b in zip(x,y)]) for y in comp] for x in comp]
    # A multiplier on the cyclic component, and arbitrary permutations of
    # the three nonzero binary pairs. These are checked on the whole small factor.
    maps=[]
    for u in range(mod[0]):
        if gcd(u,mod[0])!=1:continue
        for swap in (permutations((1,2,3)) if kind else [()]):
            if not kind:
                a=[encode([u*x,y]) for x,y in comp]
            else:
                a=[encode([u*x,*divmod((0,*swap)[2*z+b],2),y]) for x,z,b,y in comp]
            assert sorted(a)==el
            assert all(a[diff[i][j]]==diff[a[i]][a[j]]
                       for i in el[::53] for j in el[::53])
            maps.append(a)
    assert len(maps)==(4,12)[kind]
    normalized=[i for i in el if i%53 in (0,1)]
    cover={w:bytearray(636*636) for w in normalized}
    for d,e,w in rows:
        assert 0<d<e<636 and w in cover
        T=(0,d,e)
        for center in T:
            x,y=[diff[t][center] for t in T if t!=center]
            for i,j in [(x,y),(diff[0][x],diff[0][y])]:
                for f in maps:
                    a,b=f[i],f[j]
                    if a>b:a,b=b,a
                    cover[f[w]][636*a+b]=1
    accepted=0
    for w in normalized:
        pow2=[encode([t*x for x in comp[w]]) for t in range(8)]
        occupied={diff[x][y] for x in pow2 for y in pow2}
        raw=bytearray(636*636)
        if len(set(pow2))==8:
            for d in el[1:]:
                if d in occupied:continue
                for e in range(d+1,636):
                    if e not in occupied and diff[e][d] not in occupied:
                        raw[d*636+e]=1
        assert raw==cover[w],(kind,w)
        accepted+=sum(raw)
    print('type',kind,'representatives',len(rows),'expanded pairs',accepted)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    jobs=defaultdict(set)
    with open('jobs636.txt',encoding='ascii') as f:
        for line in f:
            k,d,e,w=map(int,line.split())
            assert k in (0,1) and (d,e,w) not in jobs[k]
            jobs[k].add((d,e,w))
    for k in (0,1):check(k,jobs[k])
