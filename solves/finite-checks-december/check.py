"""Independent finite examples for the publication review. Python standard library only."""
from itertools import combinations as choose, combinations_with_replacement as combos,product
from collections import defaultdict,Counter
from math import comb,factorial,gcd
import json
if not __debug__:
 raise RuntimeError("Run without -O to keep checks enabled")
D={}
def val(n,p):
 assert n
 a=0
 while n%p==0:n//=p;a+=1
 return a

# paired-factorials. Direct integer sum for odd and even cases, then factorial formula.
def seq(n):
 if n%2==0:return 0
 k=n//2
 u,v=2*factorial(3*k+1),n*factorial(k)**3
 assert u%v==0
 return (-1)**(k+1)*(u//v)
for n in range(1,105):
 assert seq(n)==sum((-1)**k*comb(n+1,k)*comb(n-1,n-k)**2 for k in range(n+1))
v=0
for n in range(3,1501,6):
 assert val(seq(n)-seq(n//3),3)==val(seq(n//3),3)+3*val(n,3)-1
 v+=1
D['paired-factorials']={'defining_sums':104,'p3_odd_values':v}

# ternary-defects. Generalized binomial sums over Z, including negative exponents.
def row(a,b,n,k):
 x=y=1;X=[1];Y=[1]
 for j in range(1,k+1):
  x=x*(a*n-j+1)//j;y=y*(j-1-b*n)//j
  X.append(x);Y.append(y)
 return [sum(X[j]*Y[i-j] for j in range(i+1)) for i in range(k+1)]
def coeff(a,b,n,c):
 k=c*n
 X=Y=1;xx=[1];yy=[1]
 for j in range(1,k+1):
  X=X*(a*n-j+1)//j;Y=Y*(j-1-b*n)//j
  xx.append(X);yy.append(Y)
 return sum(x*y for x,y in zip(xx,yy[::-1]))
cls={(0,0),(0,1),(1,0),(2,2)}
tested=0
for a,b in product(range(-4,5),repeat=2):
 good=all((coeff(a,b,3*u,1)-coeff(a,b,u,1))%27==0 for u in (1,2))
 assert good==((a%3,b%3) in cls)
 for c,u in product((1,2,3,4),(1,2,4,5)):
  B=a*b*(a+b);R=c*b*b-b+B;S=a-c*a*a-B
  right=2*u**3*sum(x*(R+(-1)**j*S) for j,x in enumerate(row(a,b,u,c*u)[:-1][::-1]))%3
  prev=coeff(a,b,u,c)
  for s in (1,2,3):
   curr=coeff(a,b,3**s*u,c)
   assert (curr-prev)%(3**(3*s))==right*3**(3*s-1),(a,b,c,u,s)
   prev=curr;tested+=1
D['ternary-defects']={'classification_parameters':81,'defect_tests':tested}

# binary-digits. Compute the x+1 multiplicity via the binomial transform mod 2.
nrows=zero=half=0
def mult(bits):
 a=bits[:]
 step=1
 while step<len(a):
  for i in range(len(a)):
   if not i&step:a[i]^=a[i+step]
  step*=2
 return a.index(1)
for g,n,h in product(range(3,66,2),range(1,11),(0,1,3,8)):
 t=val(g-1 if g%4==1 else g+1,2)
 T=2**n
 bits=[pow(g,h+k,2*T)//T for k in range(T)]
 nrows+=1
 if (g%4==1 and n<t) or (g%4==3 and n==t):
  assert not any(bits);zero+=1;continue
 L=2**max(0,n-t)
 assert all(bits[i]^bits[(i+L)%T] for i in range(T))
 assert mult(bits)==T-L-1
 if g==3 and h==0 and n>=3:
  assert mult(bits[:2*L])==L-1;half+=1
D['binary-digits']={'rows':nrows,'zero':zero,'half':half}

# coefficient-moments. Repeated convolution, comparing coefficients then moments.
N=0;M=0;C=0
for d in range(2,11):
 prev=[[1]]
 for n in range(1,84):
  b=prev[-1];r=[0]*(len(b)+d-1)
  for i,x in enumerate(b):
   for j in range(d):r[i+j]+=x
  prev.append(r)
  for p in [3,5,7,11,13]:
   if n%p or d%p==0:continue
   q=p**val(n,p);v=prev[n//p]
   for i,x in enumerate(r):
    assert (x-v[i//p])%(q*q)==0 if i%p==0 else x%q==0
    C+=1
   for e in range(2,9):
    assert (sum(x**e for x in r)-sum(x**e for x in v))%(q*q)==0
    M+=1
   N+=1
D['coefficient-moments']={'parameters':N,'coefficients':C,'moments':M}

# valuation-tuples. The two finite valuation lists and explicit extremizer.
def jets(m):
 return {A:len({2*a+b for a in A for b in A if 2*a+b<m})
         for t in choose(range(1,(m+1)//2),4) if sum(t)<m for A in [(0,*t)]}
a=jets(26);b=jets(27)
assert len(a)==231 and min(a.values())==12 and [k for k in a if a[k]==12]==[(0,2,4,6,12)]
assert [k for k in b if b[k]<=12]==[(0,2,4,8,12)]
A=(0,1,3,7,15)
assert [t for t in combos(A,5) if sum(t)==26]==[A]
D['valuation-tuples']={'below_27':len(a),'at_27':len(b),'basis_multisets':len(list(combos(A,5)))}

# odd-sumsets and representation-graphs. Translation classes in odd cyclic groups. Compute target
# multiplicity by multiset enumeration and cycle rank by binary incidence rank.
z=valid=total=graphs=mid=0
for m in range(3,32,2):
 for n in range(2,min(m,5)+1):
  for t in choose(range(1,m),n-1):
   A=(0,*t)
   if any(tuple(sorted((a-b)%m for a in A))<A for b in t):continue
   total+=1
   target=sum(A)%m
   if any(h!=A and sum(h)%m==target for h in combos(A,n)):continue
   valid+=1
   eq=len({(2*a+b)%m for a in A for b in A})==n*(n+1)//2
   w=2**n-1
   orbit=m%w==0 and any({(b+2**j*u)%m for j in range(n)}==set(A)
        for u in range(m//w,m,m//w) if gcd(m,u)==m//w for b in range(m))
   assert eq==orbit
   z+=eq
   sums={(a+b)%m for a in A for b in A};E=defaultdict(list)
   for i,j in choose(range(n),2):
    b,c=A[i],A[j]
    center=(b+c)*pow(2,-1,m)%m
    size=len({(center+a)%m for a in A}&sums)
    assert size<=3
    mid=max(mid,size)
    for a in A:E[(2*a+b+c)%m].append((1<<i)+(1<<j))
   for r,cols in E.items():
    graphs+=1
    basis={}
    for mask in cols:
     parity=1
     while mask and mask.bit_length() in basis:
      b,s=basis[mask.bit_length()];mask^=b;parity^=s
     if mask:basis[mask.bit_length()]=mask,parity
     else:assert parity==1
    assert len(cols)-len(basis)<=int(r*pow(2,-1,m)%m not in sums)
D['odd-sumsets']={'sets':total,'valid':valid,'equality':z}
D['representation-graphs']={'odd_fibers':graphs,'max_midpoint':mid}
print(json.dumps(D,indent=2))
