"""Check Theorem 4 directly from the formulas on pp. 9 and 11 (Python 3.9+).

This is a second implementation of the finite check, not a second proof
of the polynomial identity. Run without -O so assertions stay enabled.
"""
from math import comb
from functools import lru_cache
import sys

if not __debug__:
    raise RuntimeError("Run without -O")

# A term (a,b,s) denotes a + b*4^j, j >= 0. If s, allow the entire
# expression to be multiplied by 2^k for any k >= 0. Include the
# auxiliary word x=0 at the initial state. Actual x=c+1 are >= 2.
def terms(e):
    def fixed(*xs):
        return {(x,0,False) for x in xs}
    L = fixed(0,12,138) | {(2,0,True),(2,32,False),(8,32,True)}
    if e>=7:
        L |= fixed(24,48,522) | {(2,544,False),(336,0,True),(1296,0,True)}
    if e>=8:
        L |= fixed(96) | {(32,10240,True)}
    if e>=9:
        L |= fixed(26,36,56,88,112,132,180,232,516,2064,4128)
        L |= {(2,192,False),(2,256,False),(12,2048,False),
              (208,0,True),(2,8736,False)}
    return frozenset(L)

def consume(L,bit):
    """Given a union L return the union of all w with 2w+bit in L."""
    out=set()
    for a,b,shift in L:
        if shift and bit==0:
            out.add((a,b,True))  # k >= 1
        # k=0. When b is odd distinguish j=0 from all j>=1.
        if b%2:
            if (a+b)%2==bit:
                out.add(((a+b)//2,0,False))
            b*=4
        if a%2==bit:
            out.add((a//2,b//2,False))
    return frozenset(out)

def verify(e):
    assert 6<=e<=9
    d=e-1
    N=1<<e
    B=N//2
    L=terms(e)
    # Expand (1+z)^(d+t) / (1-z)^t by division at zero. Then
    # clear the denominator and check *all* higher coefficients too.
    Q=[]
    for t in range(B):
        q=[]
        for j in range(d+1):
            q.append((comb(d+t,j)-sum((-1)**k*comb(t,k)*q[j-k]
                                       for k in range(1,j+1)))%N)
        for j in range(d+1,t+d+1):
            assert (sum((-1)**(j-k)*comb(t,j-k)*q[k]
                        for k in range(d+1))-comb(d+t,j))%N==0
        Q.append([q,[(a-b)%N for a,b in zip(q+[0],[0]+q)]])
    root=tuple(((-1)**j*comb(d-1,j))%N for j in range(d))
    def normal(P):
        while P and P[-1]==0:
            P.pop()
        # Units act on the entire polynomial. Normalize at the first
        # coefficient having least 2-adic valuation, including even cases.
        u=min((x for x in P if x),key=lambda x:x&-x)
        inv=pow(u//(u&-u),-1,N)
        return tuple((x*inv)%N for x in P)

    @lru_cache(100000)
    def children(P,t,b):
        D=Q[t][b]
        # The first two product coefficients are the two child constants.
        if P[0]==0 or ((P[1] if len(P)>1 else 0)+P[0]*D[1])%N==0:
            return ()
        v=[0]*(len(P)+len(D)-1)
        for i,x in enumerate(P):
            for j,y in enumerate(D):
                v[i+j]+=x*y
        v=[x%N for x in v]
        assert len(v)<=2*e+1
        return normal(v[::2]),normal(v[1::2])

    def advance(S,t,b):
        # Empty is absorbing. A single zero constant suffices for a hit.
        W=set()
        for P in S:
            p=children(P,t,b)
            if not p:return frozenset()
            W.update(p)
        return frozenset(W)

    total=ends=0
    for r in range(B):
        todo=[(frozenset([root]),(r+1)%B,L)]
        seen=set(todo)
        for S,p,F in todo:
            if p==0:
                ends+=1
                if (0,0,False) in F:
                    # Every later zero digit is checked by graph closure.
                    assert S,(e,r,p,F,'unexpected hit')
                else:
                    T=S
                    for _ in range(11):
                        if not T:break
                        T=advance(T,r,0)
                    assert not T,(e,r,p,F,'missing hit')
            b=p%2
            G=consume(F,b)
            for a in [0,1]:
                w=(p+B*a)//2
                state=(advance(S,(r-w)%B,b),w,G)
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
        total+=len(seen)
        children.cache_clear()
    print('modulus',N,'residue classes',B,'reachable states',total,'endpoints',ends,flush=True)

if __name__=='__main__':
    for e in range(6,10):
        verify(e)
