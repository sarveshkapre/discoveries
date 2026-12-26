"""Independent of rank comparisons. Construct and verify literal recovery and privacy maps."""
from itertools import permutations, combinations
from collections import Counter
from c7 import next_share

def solve(A,B):
    """Solve AX=B over F_67. Check the entire original system."""
    m=len(A)
    n=len(A[0])
    r=len(B[0])
    assert len(B)==m and all(len(a)==n for a in A) and all(len(b)==r for b in B)
    rows=[list(a)+list(b) for a,b in zip(A,B)]
    used=[]
    for j in range(n):
        k=len(used)
        pos=next((i for i in range(k,m) if rows[i][j]),None)
        if pos is None:continue
        rows[k],rows[pos]=rows[pos],rows[k]
        f=pow(rows[k][j],-1,67)
        rows[k]=[f*z%67 for z in rows[k]]
        for i,row in enumerate(rows):
            if i!=k and row[j]:
                rows[i]=[(z-row[j]*w)%67 for z,w in zip(row,rows[k])]
        used.append(j)
    x=[[0]*r for _ in range(n)]
    for i,j in enumerate(used):x[j]=rows[i][n:]
    for a,b in zip(A,B):
        lhs=[0]*r
        for coeff,v in zip(a,x):
            if coeff:
                for i,e in enumerate(v):lhs[i]+=coeff*e
        if any((l-t)%67 for l,t in zip(lhs,b)):raise ValueError("invalid matrix identity")
    return x


def recover(X,edge):
    Y=[r for i in sorted(edge) for r in X[i]]
    return solve(list(zip(*Y)),[[int(j==i) for j in range(4)] for i in range(53)])


def private(X,T):
    Y=[r for i in sorted(T) for r in X[i]]
    return solve([r[4:] for r in Y],[[-v for v in r[:4]] for r in Y])


def construct(p,seen):
    graph={frozenset((p[j-1],p[j])) for j in range(7)}
    h=()
    for v in range(7):
        prev=h
        h+=sum(1<<u for u in range(v) if {u,v} in graph),
        if h not in seen:
            new=next_share(h,seen[prev])
            assert len(new)==7 and all(len(r)==53 and all(type(v)==int and 0<=v<67 for v in r) for r in new)
            seen[h]=seen[prev]+(new,)
    return graph,h,seen[h]


def run():
    seen={():()};cycles=edges=indep=0
    branches=Counter()
    for tail in permutations(range(1,7)):
        if tail[0]>tail[-1]:continue
        p=(0,)+tail
        graph,h,X=construct(p,seen)
        assert len(graph)==7
        for edge in graph:
            recover(X,edge)
            edges+=1
        private_views=[]
        for k in range(1,8):
            for T in combinations(range(7),k):
                if any(e.issubset(T) for e in graph):continue
                if any(not any(e.issubset((*T,j)) for e in graph) for j in set(range(7))-set(T)):continue
                private(X,T)
                private_views.append(T)
        assert len(private_views)==7 and all(len(T)==3 for T in private_views)
        indep+=len(private_views)
        cycles+=1
        adj=lambda a,n:sum(a in e and max(e)<n for e in graph)
        if all(adj(a,4)==1 for a in range(4)):
            kind='matching + '+('bridge' if adj(4,5)==2 else 'extension')
        else:
            ends=sum(adj(a,5)<2 for a in range(5))
            kind={2:'5',3:'4+1',4:'3+2'}[ends]
        branches[kind]+=1
    print('Cycles',cycles,'edges',edges,'maximal independent sets',indep)
    print('Branches',sorted(branches.items()))
    assert cycles==360 and edges==indep==2520 and len(seen)==914
    print('Verified all recovery and translation products.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    run()
