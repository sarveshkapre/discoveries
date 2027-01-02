"""Exact finite-field checks of the two-coordinate variant."""
from itertools import chain, combinations
from collections import Counter
from random import Random
from finite import rank, require, elts, mins, maximal_private
from pair import comb, Seed, families

X=({0:1},{1:1})
forms=((1,0),(0,1),(1,1))
def build(n,d,F,P,stats,fault=None):
    seed=Seed()
    seed.index=2
    def fresh():return seed.draw(),seed.draw()
    def mix(*terms):
        return tuple(comb(P,*((c,w[k]) for c,w in terms)) for k in range(2))
    def project(f,y):return comb(P,(f[0],y[0]),(f[1],y[1]))
    pads={ij:[fresh() for k in range(d-1)] for ij in combinations(range(n-1),2)}
    anchors=[]
    packets=[]
    cards=Counter()
    used=set()
    limit=[]
    for v in range(n):
        groups=[set(elts(q)[:-1]) for q in sorted(F) if q.bit_length()-1==v]
        b=len(groups)
        m=min(d-1,d-b)
        require(m>=0,F)
        limit.append(m)
        pkt=[x for ij,z in pads.items() if v in ij for y in z[:m] for x in y]
        own=None
        # Lookup and advance are separate. The three projections use one date.
        def lookup(ij):
            i,j=ij
            k=0 if fault=='flat' else min(cards[ij],d-2)
            require(k<min(limit[i],limit[j]),('calendar',n,d,F,v,ij,k))
            if (ij,k) in used:stats['reuse']+=1
            used.add((ij,k))
            return pads[ij][k]
        def grid(A,B,multiple=None):
            common=A&B
            pairs={tuple(sorted((i,j))) for i in A for j in B if i!=j}
            if multiple:
                omit={ij for ij in pairs if set(ij)<=multiple and len(set(ij)&common)==1}
                stats['omissions']+=len(omit)
                if fault!='all':pairs-=omit
            return mix((1,X),*((-1,anchors[i]) for i in common),*((-1,lookup(ij)) for ij in sorted(pairs)))
        if b==1:
            A=groups[0]
            L=A|{v} if v<n-1 else A
            pairs=list(combinations(sorted(L),2))
            own=mix((1,X),*((-1,anchors[i]) for i in A),*((1,lookup(ij)) for ij in pairs))
            cards.update(pairs)
            pkt.extend(own)
        else:
            if b%2:
                tri=groups[:3]
                stats['triangles']+=1
                union=set.union(*tri)
                multiple={i for i in union if sum(i in A for A in tri)>=2}
                if set.intersection(*tri):stats['threeway']+=1
                for f,(A,B) in zip(forms,combinations(tri,2)):
                    y=grid(A,B,multiple)
                    pkt.append(project(f,y))
                cards.update(combinations(sorted(union),2))
                groups=groups[3:]
            for j in range(0,len(groups),2):
                A,B=groups[j:j+2]
                pkt.extend(grid(A,B))
                cards.update(combinations(sorted(A|B),2))
            if b<d and v<n-1:
                own=fresh()
                pkt.extend(own)
        anchors.append(own)
        ordinary=(d+b+int(not b))*(2*n-3)
        require(len(pkt)+ordinary<=d*(4*n-4)-d,('cost',n,d,F,v))
        packets.append(pkt)
    return packets

def check(n,d,F,P,stats,fault=None):
    packets=build(n,d,F,P,stats,fault)
    def verify(I,need):
        rows=list(chain.from_iterable(packets[i] for i in I))
        got=rank(rows,P,0)-rank(rows,P,2)
        require(got==need,('recover' if need else 'private',P,n,d,F,I,got))
        stats['recover' if need else 'private']+=1
    for e in F:verify(elts(e),2)
    for I in maximal_private(n,F):verify(I,0)
    stats['total']+=1

def main():
    for n,d,P in [(5,3,2),(5,4,3),(5,5,5),(5,6,7),(6,2,2)]:
        stats=Counter()
        for F in families(n,d):check(n,d,F,P,stats)
        print((n,d,P),stats,flush=True)
    rng=Random(97388261)
    stats=Counter()
    for n in range(6,11):
        for _ in range(550):
            d=rng.randrange(2,9)
            groups=[0]*rng.randint(3,n*d//2)
            for v in range(n):
                for k in rng.sample(range(len(groups)),min(d,len(groups))):groups[k]|=1<<v
            F=mins([x for x in groups if x])
            check(n,d,F,rng.choice((2,3,5,7,11,65537)),stats)
    print('random',stats,flush=True)

if __name__=='__main__':main()
