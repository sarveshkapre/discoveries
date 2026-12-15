"""Independent check. Canonical vertex addition, incremental cone
intersection and exact dual inequalities. Standard library only."""
from collections import Counter
from math import gcd
import sys


def require(b):
    if not b:
        raise ArithmeticError('comparison failed')


def canonical(g):
    """Full invariant image, ordering by degree, then iterated cell counts."""
    n=len(g)
    parts=[tuple(range(n))]
    for _ in range(n):
        refined=[]
        masks=[sum(1<<i for i in part) for part in parts]
        for part in parts:
            by={}
            for i in part:
                code=tuple((mask & g[i]).bit_count() for mask in masks)
                by.setdefault(code,[]).append(i)
            refined.extend(tuple(by[key]) for key in sorted(by))
        if len(refined)==len(parts):
            break
        parts=refined

    def label(prefix,todo):
        if not todo:
            return tuple(sum(((g[i]>>j)&1)<<a for a,j in enumerate(prefix)) for i in prefix)
        cell=todo[0]
        tails=[]
        for i in cell:
            if any(j<i and (g[j]^g[i])&~((1<<i)|(1<<j))==0 for j in cell):
                continue
            smaller=tuple(j for j in cell if i!=j)
            tails.append(label(prefix+(i,),([smaller] if smaller else [])+todo[1:]))
        return min(tails)
    return label((),parts)


def grow(previous):
    nxt=set()
    for g in previous:
        k=len(g)
        # Relabel a minimum-degree vertex to be the new vertex.
        degree=[row.bit_count() for row in g]
        for b in range(1<<k):
            d=b.bit_count()
            if any(degree[i]+((b>>i)&1)<d for i in range(k)):
                continue
            nextG=tuple(g[i] | ((b>>i&1)<<k) for i in range(k))+(b,)
            nxt.add(canonical(nextG))
    return nxt


def maximal(g):
    n=len(g)
    out=[]
    def extend(S,idx):
        if idx==n:
            if all(S>>j&1 or S&g[j] for j in range(n)):
                out.append(S)
            return
        extend(S,idx+1)
        if not g[idx]&S:
            extend(S|(1<<idx),idx+1)
    extend(0,0)
    return sorted(out)


def blocker(edges):
    # Adjoin one element of the next unhit edge, then remove supersets.
    hit={0}
    for e in edges:
        nextH=set()
        for x in hit:
            if x&e:
                nextH.add(x)
            else:
                mask=e
                while mask:
                    nextH.add(x|(mask&-mask))
                    mask&=mask-1
        hit={x for x in nextH if all(x==y or x&y!=y for y in nextH)}
    return sorted(hit)


def extremes(n,edges):
    # Cone coordinates (degree, numerators). Entries hold extreme rays
    # paired with the bit mask of inequalities that are tight on each.
    rays=[(tuple(int(j==i) for j in range(n+1)),((1<<(n+1))-1)^(1<<i)) for i in range(n+1)]
    for k,edge in enumerate(edges,start=n+1):
        cut=1<<k
        indices=[1+i for i in range(n) if edge>>i&1]
        pos,neg,keep=[],[],[]
        for x,face in rays:
            value=sum(x[i] for i in indices)-x[0]
            if value<0:
                neg.append((x,face,-value))
            else:
                keep.append((x,face if value else face|cut))
                if value>0:pos.append((x,face,value))
        for x,s,a in neg:
            for y,t,b in pos:
                face=s&t
                if face.bit_count()<n-1:continue
                if any(u!=s and u!=t and u&face==face for _,u in rays):
                    continue
                z=[b*r+a*w for r,w in zip(x,y)]
                d=gcd(*z)
                keep.append((tuple(v//d for v in z),face|cut))
        rays=keep
    vertices=[x for x,_ in rays if x[0]]
    require(vertices and len(set(vertices))==len(vertices))
    for x in vertices:
        require(max(x)==x[0])
        require(all(sum(x[1+i] for i in range(n) if e>>i&1)>=x[0] for e in edges))
    return vertices


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def check(n,X,Y,dual):
    fractional=0
    for d,*x in X:
        if d==1:continue
        fractional+=1
        if n==5:
            require(d==(3 if dual else 2) and all(a==1 for a in x))
            f=[2 if dual else 3]*5
            scale=5
        elif dual and n>=8:
            f=[min(3*a,d+a) for a in x]
            scale=2*d
        else:
            require(n>=6)
            f=[min(9*a,6*a+d,2*d+4*a) for a in x]
            scale=6*d
        for y in Y:
            if dot(f,y[1:])<scale*y[0]:
                raise ArithmeticError(('gap',n,dual,(d,*x),y))
    return fractional


def main(limit):
    require(1<=limit<=9)
    gset={()}
    for n in range(1,limit+1):
        gset=grow(gset)
        require(len(gset)==[0,1,2,4,11,34,156,1044,12346,274668][n])
        counts=Counter()
        for i,g in enumerate(sorted(gset)):
            if i%10000==0: print('checking',n,i,flush=True,file=sys.stderr)
            H=maximal(g)
            B=blocker(H)
            require(H==blocker(B))
            X=extremes(n,H)
            Y=extremes(n,B)
            counts['primal']+=check(n,X,Y,False)
            counts['dual']+=check(n,Y,X,True)
        print(n,len(gset),counts['primal'],counts['dual'],flush=True)
        require(counts['primal']==[0,0,0,0,0,1,9,178,5289,297961][n])
        require(counts['dual']==[0,0,0,0,0,1,9,176,5621,330191][n])


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 9)
