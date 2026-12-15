"""Independent interpolation on a fixed prefix code. Uses only exact arithmetic."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from collections import Counter

leaves = [('00000', 1),
          ('00001', 0),
          ('0001', 0),
          ('001000', 1),
          ('001001000', 1),
          ('0010010010', 1),
          ('00100100110', 1),
          ('001001001110', 1),
          ('00100100111100', 1),
          ('00100100111101', 4),
          ('00100100111110', 1),
          ('00100100111111', 4),
          ('001001010', 1),
          ('001001011000', 1),
          ('00100101100100', 4),
          ('001001011001010', 4),
          ('00100101100101100', 4),
          ('00100101100101101', 2),
          ('00100101100101110', 4),
          ('00100101100101111', 2),
          ('00100101100110', 4),
          ('001001011001110', 4),
          ('00100101100111100', 4),
          ('00100101100111101', 2),
          ('0010010110011111', 2),
          ('001001011010', 2),
          ('00100101101100', 2),
          ('001001011011010', 2),
          ('00100101101101100', 2),
          ('00100101101101101', 3),
          ('001001011011011100', 2),
          ('00100101101101110100', 2),
          ('00100101101101110101', 3),
          ('00100101101101110110', 2),
          ('00100101101101110111', 3),
          ('00100101101101111', 3),
          ('00100101101110', 2),
          ('00100101101111', 3),
          ('001001011100', 1),
          ('00100101110100', 4),
          ('00100101110101', 2),
          ('00100101110110', 4),
          ('00100101110111', 2),
          ('001001011110', 2),
          ('00100101111100', 2),
          ('00100101111101', 3),
          ('00100101111110', 2),
          ('00100101111111', 0),
          ('001001100', 1),
          ('00100110100', 1),
          ('001001101010', 1),
          ('00100110101100', 1),
          ('00100110101101', 4),
          ('00100110101110', 1),
          ('00100110101111', 4),
          ('00100110110', 1),
          ('001001101110', 1),
          ('00100110111100', 1),
          ('00100110111101', 4),
          ('00100110111110', 1),
          ('00100110111111', 0),
          ('001001110', 1),
          ('001001111000', 1),
          ('00100111100100', 4),
          ('00100111100101', 2),
          ('00100111100110', 4),
          ('00100111100111', 0),
          ('00100111101', 0),
          ('0010011111', 0),
          ('00101000', 2),
          ('00101001', 0),
          ('0010101', 0),
          ('001011000', 3),
          ('001011001000', 3),
          ('00101100100100', 3),
          ('00101100100101', 0),
          ('001011001001100', 3),
          ('00101100100110100', 3),
          ('00101100100110101', 0),
          ('0010110010011011', 0),
          ('00101100100111', 0),
          ('00101100101', 0),
          ('0010110011', 0),
          ('00101101', 0),
          ('0010111', 0),
          ('001100', 0),
          ('001101000', 1),
          ('00110100100', 1),
          ('00110100101', 0),
          ('0011010011', 0),
          ('00110101', 0),
          ('0011011', 0),
          ('00111', 0),
          ('01', 0),
          ('1', 0)]
assert len(leaves)==95 and Counter(c for p,c in leaves)=={0:25,1:24,2:19,3:11,4:16}
assert all(set(p)<=set('01') for p,c in leaves)
assert all(not (p.startswith(q) or q.startswith(p)) for (p,i),(q,j) in combinations(leaves,2))
assert sum(F(1,2**len(p)) for p,c in leaves)==1
def box(path):
 b=[(F(0),F(1)) for _ in range(3)]
 for i,bit in enumerate(path):
  ax=i%3;l,r=b[ax];m=(l+r)/2;b[ax]=(l,m) if bit=='0' else (m,r)
 return b
def polys(T,Z,V,case,choice):
 # Evaluate the reduced weights from the four Euler factors, before using any simplified ratios.
 a=2/T;b=(11*a+2)/(12*V);s=Z/((1-Z)*T)
 W=lambda e:(s+e)*prod(a+b+j-e for j in (0,1,2))
 p,q,r,t=[W(i)/W(j) for i,j in [(0,1),(2,1),(a,a+1),(a+2,a+1)]]
 X=q/t; Y=p/r; C=(a*a-4)/(a*a-1)
 D=11+T; U=12*V; B=1-Z
 xd=(Z+T*B)*(Z+(2+2*T)*B)*(2*D+2*U+T*U)*(2*D-2*T*U)
 yd=(Z+T*B)*(Z+2*B)*(2*D+2*U-T*U)*(2*D+2*T*U)
 cd=4-T*T
 if case=='S':return ((2+2*T)*(2+T)-(2-2*T)*(2-T)*X)*xd
 if case=='E':return (C*(2*(2-T)-(2-2*T)*X)-2*Y)*cd*xd*yd
 lam=2+(F(9,10), F(17,20), F(19,20))[choice-2]*(a-2)
 ap=p*lam/(lam-1);aq=q*(lam-2)/(lam-1)
 br=r*(a-lam)/(a+1-lam);bt=t*(a+2-lam)/(a+1-lam)
 mid=10*T*(lam-1);high=10*T*(a+1-lam)
 if case=='P':return (ap-br)/r*mid*high*yd
 diff=4*C*(ap-br)*(bt-aq)/(r*t)-((ap*bt-aq*br)/(r*t))**2
 return diff*cd*(mid*high*xd*yd)**2
def expand(vals):
 # Interpolate values at 1,2,... on the ordinary power basis.
 vals=list(vals);coeff=[F(0)]*len(vals);w=[F(1)]
 for i in range(len(coeff)):
  for j,k in enumerate(w):coeff[j]+=vals[0]*k
  vals=[y-x for x,y in zip(vals,vals[1:])]
  w=[(u-(i+1)*v)/(i+1) for u,v in zip([F(0)]+w,w+[F(0)])]
 return coeff
signed = {}
total=0
for path,choice in leaves:
 cases=('S','E','PQ','PQ','PQ')[choice]
 b=box(path)
 for case in cases:
  d={'S':(6,2,2),'E':(10,4,4),'P':(5,2,2),'Q':(20,8,8)}[case]
  keys=list(product(*(range(di+1) for di in d)))
  c={}
  for key in keys:
   g=[i+1 for i in key]
   x=[(l+r*n)/(n+1) for (l,r),n in zip(b,g)]
   c[key]=polys(*x,case,choice)*prod((1+n)**d0 for n,d0 in zip(g,d))
  for i in range(3):
   for key in keys:
    if key[i]:continue
    ks=[key[:i]+(j,)+key[i+1:] for j in range(d[i]+1)]
    for k,v in zip(ks,expand(c[k] for k in ks)):c[k]=v
  assert min(c.values())>=0 and max(c.values())>0
  # Each of the 27 faces including the relative interior is handled exactly.
  signed[path,case]={face for face in product((-1,0,1),repeat=3) if
    any(all(u==0 or i==(0 if u<0 else h) for i,u,h in zip(key,face,d))
        for key,value in c.items() if value)}
  total+=len(keys)
print('Rational interpolation samples:',total)
cells=[(p,box(p),('S','E','PQ','PQ','PQ')[i]) for p,i in leaves]
coords=[]
for j in range(3):
 cuts=sorted({x for _,cell,_ in cells for x in cell[j]})
 coords.append((cuts[1:] if j==2 else cuts[1:-1])+[(a+b)/2 for a,b in zip(cuts,cuts[1:])])
checks=0
for x in product(*coords):
 for path,b,cases in cells:
  if not all(l<=u<=h for u,(l,h) in zip(x,b)):continue
  face=tuple(-1 if u==l else 1 if u==h else 0 for u,(l,h) in zip(x,b))
  if all(face in signed[path,case] for case in cases):break
 else:raise AssertionError(x)
 checks+=1
assert checks==12586
print('All 95 boxes and',checks,'strata passed, using the original weights directly.')
