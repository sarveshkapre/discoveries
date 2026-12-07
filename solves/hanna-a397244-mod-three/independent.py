"""Independent exact mod-three verification.

State (a,b) denotes x**a D(x)**b, D=1/C,
and C=1+x+x**3 D(x**3).  Coefficient arithmetic in F_3.
"""
from verify_a397244 import T, O, mul, residue
from collections import deque

cpow=[{(0,0):1},{(0,0):1,(1,0):1,(3,1):1}]
cpow.append(mul(cpow[1],cpow[1]))
def section(A,d):
    B={}
    for (a,b),v in A.items():
        q=(b+2)//3
        for (i,j),w in cpow[3*q-b].items():
            if (i+a)%3 == d:
                p=((i+a-d)//3,j+q)
                B[p]=(B.get(p,0)+v*w)%3
    return {k:v for k,v in B.items() if v}

start={(0,0):1,(1,0):1,(3,3):1}
queue=deque([(start,0)])
seen={}
while queue:
    A,k=queue.popleft()
    key=tuple(sorted(A.items()))
    if k in seen:
        assert seen[k]==key, (k,seen[k],key)
        continue
    seen[k]=key
    assert sum(v for (a,b),v in A.items() if a==0)%3==O[k]
    for d,j in enumerate(T[k]):
        queue.append((section(A,d),j))
assert len(seen)==len(set(seen.values()))==10
for k,p in sorted(seen.items()):
    print(k, p, T[k], O[k])

# Test the published defining diagonal independently, with no companion or
# inversion identity. Compute powers for the already-known lower coefficients,
# then solve for c_n (its coefficient in the defining diagonal is exactly 1).
def times(f,g,n):
    h=[0]*(n+1)
    for i,u in enumerate(f):
        if u:
            for j,w in enumerate(g[:n+1-i]):
                if w:
                    h[i+j]=(h[i+j]+u*w)%3
    return h
def coefficients_power(f,e,n):
    r=[1]
    while e:
        if e%2:r=times(r,f,n)
        e//=2
        if e:f=times(f,f,n)
    return r
c=[1,1]
for n in range(2,301):
    a=coefficients_power(c,2*n,n)
    b=times(a,c,n)
    c.append(((2*n-1)*b[n]-2*n*a[n])%3)
    assert c[-1]==residue(n),(n,c[-1],residue(n))
print('Direct defining diagonal agrees through index 300.')
