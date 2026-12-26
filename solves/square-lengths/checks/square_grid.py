"""Exact additional check of all N congruent to 2 modulo 4 through 402,
and of the two small angle reductions in the paper.
"""
from functools import lru_cache
from chords import cyclotomic
from itertools import combinations
from collections import defaultdict
def values(m):
    P=cyclotomic(m)
    V=[[1]+[0]*(len(P)-2)]
    for _ in range(m):
        v=V[-1]
        V.append([a-v[-1]*b for a,b in zip([0]+v[:-1],P)])
    assert V[0]==V[-1]
    B=1+16*max(max(map(abs,v)) for v in V)
    def z(v):
        a=0
        for t in v:a=a*B+t
        return a
    @lru_cache(None)
    def cos2(i): return z(V[i%m])+z(V[-i%m])
    return cos2

def oddhalf(N):
    c=values(2*N)
    # The two axes differ by N/2, an odd integer in units of pi/N.
    def chords(m):
        D=defaultdict(list)
        for x in range(N):
            y=(m-x)%N
            if x>=y:continue
            i=(x*2-m)%(2*N)
            l=min(i,2*N-i)
            D[N//2-l].append((x,y))
        assert len(D)==(N//2 if m%2 else N//2-1) and all(len(g)==1 for g in D.values())
        L=defaultdict(list)
        for i,j in combinations(sorted(D),2):
            L[c(N//2-j)-c(N//2-i)].append(max(abs(i),abs(j)))
        return L
    A=chords(0)
    B=chords(N//2)
    assert all(min(A[v])+min(B[v])>N//2 for v in A.keys()&B.keys())

def survivors(m):
    h=values(m)
    assert m%4==0
    u=m//4
    L=defaultdict(list)
    for i in range(1,u):
        for j in range(1-i,i+1):
            L[h(u-i)+h(u-j)].append((i,j))
    E=set()
    for group in L.values():
        for i,j in group:
            for k,l in group:
                if i>k and i+k<=u:
                    E.add((i,j,k,l))
    q=m//60
    B={(q*a,q*b,q*c,q*d) for a,b,c,d in
        [(9,-5,3,0),(9,-3,5,0),(9,0,5,3),(11,-5,3,1)]}
    A={(10*q+t,t-10*q,t,0) for t in range(1,(5*q)//2+1)}
    assert E==A|B
    print('grid',m,'triangle family',len(A),'sporadic',len(B))
if __name__=='__main__':
    survivors(60)
    survivors(420)
    for N in range(6,403,4):oddhalf(N)
    print('No squares at the 100 outer orders 6, 10, ..., 402.')
