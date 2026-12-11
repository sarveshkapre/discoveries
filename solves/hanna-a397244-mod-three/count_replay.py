#!/usr/bin/env python3
"""Audit the nonzero recurrence and the balance of residues 1 and 2."""
from verify_a397244 import T, O

def mul(v):
    return tuple(sum(v[j] for j in row) for row in T)

nz = tuple(int(x != 0) for x in O)
sign = tuple((0, 1, -1)[x] for x in O)
a, b, c = mul(nz), mul(mul(nz)), mul(mul(mul(nz)))
offset = tuple(z-2*y-2*x for x, y, z in zip(a,b,c,strict=True))
assert offset == (-3,0,-3,0,0,0,0,0,0,0)
assert mul(offset) == offset
s1, s2 = mul(sign), mul(mul(sign))
s3, s4 = mul(s2), mul(mul(s2))
assert all(z-3*y+6*x-4*w == 0 for w,x,y,z in zip(sign,s1,s3,s4,strict=True))

# Independently compute the series modulo 3 using only CD=1 and
# C=1+x+x^3 D(x^3), without evaluating the digit automaton.
limit = 3**9
C, D = [1] + [0]*(limit-1), [1] + [0]*(limit-1)
C[1] = 1
for n in range(1,limit):
    if n % 3 == 0:
        C[n] = D[n//3-1]
    D[n] = (-D[n-1] - sum(C[j]*D[n-j] for j in range(3,n+1,3))) % 3
counts = []
for k in range(10):
    n = 3**k
    r1, r2 = C[:n].count(1), C[:n].count(2)
    assert r1+r2 == nz[0] and r1-r2 == sign[0], k
    if k:
        assert r1-r2 == 1+2**(k-1) - (2**(k//2-1) if k%2 == 0 else 0), k
    counts.append((k,r1,r2))
    nz, sign = mul(nz), mul(sign)
print("Matrix certificates and 19,683 coefficients verified:", counts)
