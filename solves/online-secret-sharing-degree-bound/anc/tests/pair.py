"""Test the extra scalar on entire families using exact modular rank.

This implementation counts all common events. One event may stand for
two groups. It verifies that changing an input secret never changes the
distribution of a maximal private view, and that every minimal group can
recover. The theoretical proof covers arbitrary orders and sizes.
"""
from itertools import chain, combinations
from random import Random
from collections import Counter
from finite import rank, elts, maximal_private, mins, require
def comb(P,*terms):
    d={}
    for c,f in terms:
        for i,w in f.items():d[i]=(d.get(i,0)+w*c)%P
    return {i:a for i,a in d.items() if a}

A={0:1}
class Seed:
    def __init__(self):self.index=1
    def draw(self):
        i=self.index
        self.index+=1
        return {i:1}



def families(n,d):
    def extend(F, R, degrees):
        yield F
        for z,e in enumerate(R):
            nxt=tuple(x+((e>>i)&1) for i,x in enumerate(degrees))
            seen=sum(1<<i for i,s in enumerate(nxt) if s==d)
            yield from extend(F+(e,),[t for t in R[z+1:] if not t&seen and e&t!=e],nxt)
    return extend((),list(range(1,1<<n)),(0,)*n)

def make(n,d,F,P,stats,fault=None):
    pool=Seed()
    pads={t:[pool.draw() for _ in range(d-1)] for t in combinations(range(n-1),2)}
    packets=[]
    values=[]
    supplied=[]
    # One clock tick per event, including those not charging that pair.
    counts=Counter()
    seen=set()
    def event(people,terms):
        out=[]
        for ij in terms:
            require(ij in pads and set(ij)<=set(people),('label',v,d,F))
            ix=0 if fault=='flat' else min(counts[ij],d-2)
            if (ij,ix) in seen:stats['used twice']+=1
            seen.add((ij,ix))
            for i in ij:require(ix<supplied[i],('pad account',i,ij,ix,F))
            out.append(pads[ij][ix])
        counts.update(combinations(sorted(people),2))
        return out
    for v in range(n):
        events=[elts(q)[:-1] for q in sorted(F) if q.bit_length()==v+1]
        b=len(events)
        m=min(d-1,d-b)
        require(m>=0,('invalid',F))
        supplied.append(m)
        packet=[a for ij,p in pads.items() if v in ij for a in p[:m]]
        if b>=4:stats["many"]+=1
        for ix in range(0,b-1,2):
            L,R=events[ix:ix+2]
            common=set(L)&set(R)
            cross={tuple(sorted((i,j))) for i in L for j in R if i!=j}
            if fault=='skip':cross={t for t in cross if not set(t)&common}
            if common:stats['overlap']+=1
            z=event(set(L)|set(R),sorted(cross))
            val=comb(P,(1,A),*((-1,values[i]) for i in common),*((-1,p) for p in z))
            packet.append(val)
        for ix in range(b-b%2,b):
            L=events[ix]
            J=L+(v,) if b==1 and v<n-1 and fault!='omit' else L
            z=event(J,combinations(J,2))
            val=comb(P,(1,A),*((-1,values[i]) for i in L),*((1,p) for p in z))
            packet.append(val)
        if b!=1:
            val=pool.draw() if b<d else None
            if b<d and v<n-1:packet.append(val)
        values.append(val)
        # ordinary copies have d-b reserves, two outputs per old group,
        # and a fresh value exactly when no group was completed.
        H=n-2+int(d>=4 and d%2==0)
        ordinary=(d+b+int(not b))*H
        require(len(packet)+ordinary<=d*(2*H+1)-d//2,('cost',v,n,F,d,b))
        packets.append(packet)
    return packets

def test(n,d,F,P,stats,fault=None):
    packets=make(n,d,F,P,stats,fault)
    def verify(I,need):
        r=list(chain.from_iterable(packets[i] for i in I))
        got=rank(r,P,0)-rank(r,P,1)
        require(got==need,('recovery' if need else 'privacy',P,n,F,I,got))
        stats['recovery' if need else 'privacy']+=1
    for e in F:verify(elts(e),1)
    for I in maximal_private(n,F):verify(I,0)
    stats['total']+=1

def main():
    for d in range(2,7):
        n=6 if d==2 else 5
        stats=Counter()
        for i,F in enumerate(families(n,d)):
            test(n,d,F,7,stats)
        print(n,d,stats,flush=True)
    rng=Random(314159)
    stats=Counter()
    for n in range(6,11):
        for _ in range(400):
            d=rng.randrange(2,8)
            groups=[0]*rng.randint(3,n*d//2)
            for v in range(n):
                for k in rng.sample(range(len(groups)),min(d,len(groups))):
                    groups[k]|=1<<v
            F=mins([x for x in groups if x])
            test(n,d,F,rng.choice((2,3,5,7,11,65537)),stats)
    print('random',stats,flush=True)

if __name__=='__main__':main()
