#!/usr/bin/env python3
"""A397244 interval-count certificates. Requires Python 3 and NumPy.
No imports from the upstream project. All coefficient arithmetic is exact.
"""
import numpy as np
from math import log

T = ((1,2,3),(1,4,5),(2,3,3),(3,3,3),(4,6,7),
     (8,3,7),(4,3,9),(4,5,7),(8,5,9),(8,6,9))
O = (1,1,1,0,1,2,1,1,2,2)
S = tuple((0,1,-1)[v] for v in O)
M = tuple(tuple(row.count(j) for j in range(10)) for row in T)

def advance(v):
    return tuple(sum(v[i]*M[i][j] for i in range(10)) for j in range(10))

def read(n, state=0):
    while n:
        n,d = divmod(n,3)
        state = T[state][d]
    return O[state]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def signed_max(k):
    if k == 0: return 1
    if k%2: return 1+2**(k-1)
    return 2**(k-1)+2**(k//2-1)

def signed_prefix(k):
    if not k: return 1
    return 1+2**(k-1)-(2**(k//2-1) if k%2==0 else 0)

# Enumerate every possible terminal signed-weight vector for a high-digit suffix.
orbit = [S]
for w in orbit:
    for d in range(3):
        z = tuple(w[T[i][d]] for i in range(10))
        if z not in orbit: orbit.append(z)
assert len(orbit)==23
assert all(w[3]==0 and w[8]==-w[4] and w[6]==-w[5] and w[9]==-w[7] for w in orbit)
v = (1,)+(0,)*9
N=[]
p=q=r=0
for k in range(201):
    total = sum(v)-v[3]
    N.append(total)
    assert dot(v,S)==signed_prefix(k)
    assert max(abs(dot(v,w)) for w in orbit)==signed_max(k)
    if k>=1:
        assert v[0]==0 and v[1]==v[2]==1
        assert (v[4]-v[8],v[5]-v[6],v[7]-v[9])==(p,q,r)
        assert p>=0 and q>=0 and r>=0
        assert p+r==2**(k-1)-1
        assert q==(2**(k//2-1) if k%2==0 else 0)
        assert dot(v,tuple((0,1,-1)[read(8,i)] for i in range(10))) == 1+p+q+r
        p,q,r=1+p-q+r,1-p+r,p+q+r
    v=advance(v)
    if k>=3: assert N[k]==2*N[k-1]+2*N[k-2]-3
print('All 23 terminal signed-weight vectors; exact maxima and recurrences through k=200.')

# Independent diagonal definition, not the mod-three functional equation.
def power(f,e,n):
    out=np.array([1],dtype=np.int64)
    shift=1
    while e:
        e,d=divmod(e,3)
        sparse=np.zeros(min(n,(len(f)-1)*shift)+1,dtype=np.int64)
        sparse[::shift]=f[:len(sparse[::shift])]
        for _ in range(d): out=np.convolve(out,sparse)[:n+1]%3
        shift*=3
    return out

def direct_diagonal(limit):
    c=np.zeros(limit+1,dtype=np.int64);c[:2]=1
    for n in range(2,limit+1):
        f=c[:n]
        a=power(f,2*n,n)
        b=np.convolve(a,f)[:n+1]%3
        c[n]=((2*n-1)*b[n]-2*n*a[n])%3
    return c

diag=direct_diagonal(400)
assert all(int(x)==read(n) for n,x in enumerate(diag))
print('Original Hanna diagonal independently solved through n=400.')

# Independent coefficient generation from CD=1 and C=1+x+x^3 D(x^3).
K=10; limit=3**K
D=np.zeros(limit,dtype=np.int64);D[0]=1
C=np.zeros(limit,dtype=np.int64);C[:2]=1
for n in range(1,limit):
    if n%3==0: C[n]=D[n//3-1]
    m=n//3
    D[n]=(-int(D[n-1])-int(np.dot(D[:m],D[n-3::-3][:m])))%3 if m else -D[n-1]%3
assert np.array_equal(C[:len(diag)],diag)
assert all(int(x)==read(n) for n,x in enumerate(C))
print(f'All {limit:,} coefficients agree with the automaton.')

counts=(C!=0).astype(np.int64)
signs=np.choose(C,[0,1,-1]).astype(np.int64)
blocks=0
for k in range(K+1):
    L=3**k
    nz=counts.reshape(-1,L).sum(axis=1)
    sg=signs.reshape(-1,L).sum(axis=1)
    blocks+=len(nz)
    assert nz.max()==N[k] and nz[0]==N[k]
    assert np.abs(sg).max()<=signed_max(k)
    if k%2 or k==0: assert sg[0]==signed_max(k)
    if k%2==0 and k>=2 and len(sg)>8: assert sg[8]==signed_max(k)
    if len(nz)>=2:
        expected = 1+N[k+1]-N[k] if k>=1 else 2
        assert nz[0]+nz[1]==expected
    print(k,int(nz[0]),int(sg[0]),signed_max(k))
print(f'{blocks:,} aligned intervals checked against independently generated coefficients.')
print('alpha=',log(1+3**.5,3),'beta=',log(2,3))
