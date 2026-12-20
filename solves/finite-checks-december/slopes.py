from pathlib import Path
from math import comb
import json,hashlib
def B(z,k):
 if z<0:return (-1)**k*comb(-z+k-1,k)
 return comb(z,k)
def A(a,b,c,n):
 return sum(B(a*n,j)*B(b*n,c*n-j)*(-1)**(c*n-j) for j in range(c*n+1))
def D(a,b,c,u):return (A(a,b,c,3*u)-A(a,b,c,u))%27
assert D(-2,3,2,2)==9
assert [u for u in range(1,17) if u%3 and D(5,3,4,u)]==[16] and D(5,3,4,16)==9
assert all(D(-2,6,2,u)==0 for u in range(1,82) if u%3)
assert all(D(a,b,c,u)==0 for a in range(-3,4) for b in range(-3,4) for c in (3,6,9) for u in (1,2,4,5,7,8))
print('Passed the two nonzero witness checks including u=16, 54 checks for the invariant example and 882 automatic-slope checks.')
