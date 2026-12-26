"""Check the opening diagram against the actual scheme. Use one-based names as in print."""
from itertools import combinations
import sys
sys.path.insert(0,'.')
from c7 import next_share
from verify import rank
def check(p):
    es={frozenset(pair) for pair in zip(p,p[1:])}
    if len(p)==7:es.add(frozenset([p[0],p[-1]]))
    X=();h=()
    for i in range(1,len(p)+1):
        h+=sum(1<<(j-1) for j in range(1,i) if {j,i} in es),
        X+=next_share(h,X),
    def info(*T):
        Y=[r for v in T for r in X[v-1]]
        return rank(Y)-rank(r[4:] for r in Y)
    for k in range(len(p)+1):
        for T in combinations(p,k):
            assert info(*T)==4*any(e<=set(T) for e in es)
    if len(p)==7:
        assert info(7,2)==info(7,5)==4 and info(1,3,7)==0
        print('pair 2,7 and pair 5,7 recover four symbols each. Group 1,3,7 has zero information.')
    return X,h
path=(2,1,6,3,4,5)
x,h=check(path)
y,g=check(path+(7,))
assert h==g[:-1] and x==y[:-1]
print('First six assignments identical. Arrival masks',g)
# Specialize to L(t)=3+2t+t^2+t^3, so L(5)=29. U_2=r5, V_2=r5+L(5),
# w=r15. Zeroing other independent coordinates picks a single possible deal.
def trial(m,u,w):
    z=[0]*53
    z[:4]=[(m-26)%67,2,1,1]
    assert sum(c*5**i for i,c in enumerate(z[:4]))%67 == m
    if m==29: assert z[:4]==[3,2,1,1]
    z[5]=u;z[15]=w
    def slot(i,j):return sum(v*a for v,a in zip(z,y[i-1][j-1]))%67
    assert slot(1,2)==u and slot(2,2)==(u+m)%67 and slot(2,5)==slot(3,2)==w
    assert slot(6,3)==slot(2,2) and slot(7,2)==(u+w)%67
    return slot(6,3),slot(7,2)
assert trial(29,11,17)==(40,28)
for m in range(67):assert trial(m,(40-m)%67,(m-12)%67)==(40,28)
print('Worked example and all 67 alternative evaluations agree with the issued rows.')
