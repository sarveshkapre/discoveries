"""Independent guide audit. Reconstruct a fresh word from the root path at each leaf.
No code or tables from the generator. Uses integer arithmetic and the standard library."""
from functools import lru_cache
from pathlib import Path
from collections import Counter

@lru_cache(maxsize=250000)
def distance(z,b,t):
    # t is the doubled sum of descent heights minus their count.
    limit=0
    for k in range(b+1):
        if k:
            altitude=(b-k)//9
            limit+=min(2*(k-z)-1, max(-2*z, 2*altitude-1))
        if k>=z and k*k>=-t and t<=limit and (k-t)%2==0:
            return k
    return None

def feasible(items,g):
    @lru_cache(None)
    def chain(previous,d,remaining):
        if not remaining:
            return True
        x,v=previous
        available=[]
        for j,(y,w) in enumerate(remaining):
            gap=distance(y-x,g-1-9*y-d,w-v+2*(y-x)*d)
            if gap is None:
                return False
            available.append((d+gap,j))
        return any(chain(remaining[j],rank,remaining[:j]+remaining[j+1:])
                   for rank,j in available)
    return chain((0,0),0,tuple(sorted(items)))

def cut(word):
    # Prefix sums P and heights H. A witness is a previous appearance of
    # (height H[j]-1, intercept P[j+1] - (j+1)*(H[j]-1)).
    H=P=0
    seen=set()
    live=[]
    forbidden=False
    for j,e in enumerate(word):
        z=H-1
        r=(j+1)*z-(P+H)
        if (z,-r) in seen:
            if e<0:
                forbidden=True
        elif e>0:
            live.append((z,r-z*(z+1)//2))
        seen.add((H,P-j*H))
        P+=H
        H+=e
    return 9*H-word.count(-1),forbidden,live[::-1]

class Rejected(Exception):
    pass

def check(tape,cap=88,fuel=79):
    tally=Counter()
    pos=0
    def require(ok):
        if not ok:
            raise Rejected
    def visit(word,g):
        nonlocal pos
        require(pos<len(tape) and g<=cap and len(word)<fuel)
        tally["depth"]=max(tally["depth"],len(word))
        tally["credit"]=max(tally["credit"],g)
        c=tape[pos]
        pos+=1
        if c==35:
            tally["splits"]+=1
            visit((1,)+word,g+9)
            visit((-1,)+word,g-10)
        else:
            credit,forbidden,live=cut(word)
            require(credit==g)
            if c==36:
                require((bool(word) and g<=0) or forbidden)
                tally["record" if g<=0 else "forbidden"]+=1
                return
            m=c-36
            require(0<m<=14 and pos+m<=len(tape))
            indices=[x-35 for x in tape[pos:pos+m]]
            require(len(set(indices))==m and min(indices)>=0 and max(indices)<len(live))
            require(not feasible([live[i] for i in indices],g))
            pos+=m
            tally["largest subset"]=max(tally["largest subset"],m)
            tally["single" if m==1 else "joint"]+=1
    visit((),0)
    require(pos==len(tape))
    return tally

if __name__=="__main__":
    tape=Path("guide.txt").read_bytes()
    tally=check(tape)
    print("Independent traversal:",dict(tally),"bytes",len(tape))
    for name,test,cap,fuel in [
        ("premature leaf",b"$",88,79),
        ("truncated",tape[:31],88,79),
        ("invalid index",b"%~",88,79),
        ("too little fuel",tape,88,4),
        ("credit overrun",tape,20,79)]:
        try:
            check(test,cap,fuel)
        except Rejected:
            print("Rejected:",name)
        else:
            raise RuntimeError(name)
    # Direct examples for the walk and recurrence.
    if cut((1,-1,1,1,1))[2] != cut((1,-1,1,1,-1))[2] or not cut((1,-1,1,1,-1))[1]:
        raise RuntimeError("witness detection")
    seq=[0]
    seen={0}
    for i in range(1,100001):
        v=seq[-1]-i
        seq.append(v if v>=0 and v not in seen else seq[-1]+i)
        seen.add(seq[-1])
    if seq[:11]!=[0,1,3,6,2,7,13,20,12,21,11]:
        raise RuntimeError("recurrence")
    print("Direct sample a(100000):",seq[-1])

    w=tuple(1 if c=="+" else -1 for c in "++--+++++-+-----+++++-+-+----+-++++-+-+-+-+-+-+--+++--+++-+-+-+++")
    g,bad,live=cut(w)
    requests=((3,9),(3,-6),(3,-24))
    if g!=53 or bad or not all(x in live for x in requests):
        raise RuntimeError("triple origins")
    for (z,v),i,d in zip(requests,(20,42,54),(15,6,6)):
        r=sum(z-sum(w[:j]) for j in range(i+1))
        if w[i]!=1 or sum(w[:i])!=z+1 or r-6!=v or distance(z,25,v)!=d:
            raise RuntimeError("example coordinates")
    if feasible(requests,g) or not all(feasible([y for y in requests if y!=x],g) for x in requests):
        raise RuntimeError("unexpected decision")
    print("65-step suffix: every pair passes, triple fails.")
