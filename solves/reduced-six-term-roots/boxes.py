"""Dyadic sign proof for the six-term reduction. Run with assertions enabled."""
from collections import defaultdict, Counter
from itertools import product
class Poly(dict):
    def __init__(self, p=0):
        if isinstance(p,int): p={(0,0,0):p} if p else {}
        super().__init__((m,c) for m,c in p.items() if c)
    def __add__(self,o):
        o=Poly(o);z=defaultdict(int,self)
        for m,c in o.items():z[m]+=c
        return Poly(z)
    __radd__=__add__
    def __neg__(self):return Poly({m:-c for m,c in self.items()})
    def __sub__(self,o):return self+-Poly(o)
    def __rsub__(self,o):return Poly(o)+(-self)
    def __mul__(self,o):
        z=defaultdict(int)
        for (i,j,k),c in self.items():
            for (p,q,r),d in Poly(o).items():z[i+p,j+q,k+r]+=c*d
        return Poly(z)
    __rmul__=__mul__
# T=2/a, Z=2s/(a+2s), V=(11a+2)/(12b).  All open except V=1 is included.
T,Z,V=[Poly({m:1}) for m in [(1,0,0),(0,1,0),(0,0,1)]]
c,den=11,12
D=c+(den-c)*T
U=den*V
A=1-Z
Xn=(Z+2*T*A)*(Z+(2+T)*A)*(2*D+2*U-2*T*U)*(2*D+T*U)
Xd=(Z+T*A)*(Z+(2+2*T)*A)*(2*D+2*U+T*U)*(2*D-2*T*U)
Yn=Z*(Z+(2+T)*A)*(2*D+2*U+2*T*U)*(2*D-T*U)
Yd=(Z+T*A)*(Z+2*A)*(2*D+2*U-T*U)*(2*D+2*T*U)
# Lower k^2/(4rt) >= C = Cn/Cd, and upper imposes X >= (a+2)(a+1)/[(a-2)(a-1)].
Cn=4-4*T*T; Cd=4-T*T
blocked=(2+2*T)*(2+T)*Xd - (2-2*T)*(2-T)*Xn
# g=1, use the projected binomial positive pole and lower sign test.
end=Cn*(2*(2-T)*Xd-(2-2*T)*Xn)*Yd-2*Cd*Yn*Xd
def interior(g,d):
 # lambda=2+(g/d)(a-2). Write L=d*(2/a)*lambda.
 L=2*g+2*(d-g)*T; mid=L-d*T; hi=2*d-L; hi_mid=hi+d*T
 mden=mid; mnum=L; nnum=L-2*d*T
 uden=hi_mid; unum=hi; vnum=hi+2*d*T
 # Pn = m*Y - u; Qn = v-n*X. Each dimensionless, numerator below.
 Pn=mnum*Yn*uden-unum*mden*Yd
 Qn=vnum*mden*Xd-nnum*Xn*uden
 # m*v*Y-u*n*X. prod of Qn,Pn denominators vs squared numerator.
 N=mnum*vnum*Yn*Xd-unum*nnum*Xn*Yd
 good=4*Cn*Pn*Qn*Xd*Yd-Cd*N*N
 # good>0 forces Pn,Qn have common sign. Need at least one proven positive separately.
 return Pn,Qn,good
def strip(p):
 mins=tuple(min(m[i] for m in p) for i in range(3))
 return Poly({tuple(m[i]-mins[i] for i in range(3)):c for m,c in p.items()})
def degrees(p):return tuple(max(m[i] for m in p) for i in range(3))
groups=[[strip(blocked)],[strip(end)]]+[[strip(p) for p in (v[0],v[2])] for v in [interior(9,10),interior(17,20),interior(19,20)]]

MAXDEPTH=20
AXES=(0,1,2)
from functools import lru_cache
from math import comb,lcm
@lru_cache(None)
def lines(deg,axis):
 A,B,C=[n+1 for n in deg];sizes=(A,B,C);stride=(B*C,C,1)[axis]
 return [[(i*B+j)*C+k+stride*z for z in range(sizes[axis])] for i,j,k in product(range(A),range(B),range(C)) if (i,j,k)[axis]==0]
def bern(p):
 deg=degrees(p); A,B,C=[d+1 for d in deg];v=[p.get((i,j,k),0) for i,j,k in product(range(A),range(B),range(C))]
 for axis,d in enumerate(deg):
  scale=lcm(*(comb(d,i) for i in range(d+1)))
  weights=[[comb(k,i)*(scale//comb(d,i)) for i in range(k+1)] for k in range(d+1)]
  for line in lines(deg,axis):
   x=[v[i] for i in line]
   for i,w in zip(line,weights):
    v[i]=sum(a*b for a,b in zip(x,w))
 return (deg,v)
def split(poly,axis):
 deg,v=poly;d=deg[axis]; l=[0]*len(v);r=l[:]
 for line in lines(deg,axis):
  x=[v[i] for i in line]
  for j in range(d+1):
   l[line[j]]=x[0]<<(d-j);r[line[d-j]]=x[-1]<<(d-j)
   x=[a+b for a,b in zip(x,x[1:])]
 return (deg,l),(deg,r)
stats=Counter();unc=[];leaves=[]
def cover(gg,path,lv):
 for i,grp in enumerate(gg):
  if grp is not None and all(min(v)>=0 and max(v)>0 for deg,v in grp):
   leaves.append((path,i));stats[i]+=1;stats['depth']=max(stats['depth'],lv);return
 gg=[grp if grp and all(max(v)>0 for deg,v in grp) else None for grp in gg]
 if len(unc)>2 or lv>=MAXDEPTH or not any(gg):
  unc.append(path);return
 axis=AXES[lv%len(AXES)]; l=[];r=[]
 for grp in gg:
  if not grp: l.append(None);r.append(None);continue
  pairs=[split(p,axis) for p in grp];l.append([v[0] for v in pairs]);r.append([v[1] for v in pairs])
 cover(l,path+'0',lv+1);cover(r,path+'1',lv+1)
gg=[[bern(p) for p in grp] for grp in groups]
cover(gg,'',0)
print('verified leaves',stats,'unresolved',len(unc),unc[:1])

assert not unc and len(leaves)==95
print('Disjoint interiors. Leaves, by test:', [stats[i] for i in range(5)])
from fractions import Fraction as F

root = gg
certificates=leaves
boxes = []
for bits, choice in certificates:
    intervals = [(F(0),F(1)) for _ in range(3)]
    polynomials = root[choice]
    for level, bit in enumerate(bits):
        axis = level % 3
        side = int(bit)
        lo, hi = intervals[axis]
        mid = (lo + hi) / 2
        intervals[axis] = (mid, hi) if side else (lo, mid)
        polynomials = [split(p,axis)[side] for p in polynomials]
    boxes.append((intervals, polynomials))


@lru_cache(None)
def positive_on_face(cell, positions):
    for degrees, values in boxes[cell][1]:
        candidates = []
        for indices, value in zip(product(*(range(d+1) for d in degrees)), values):
            if all(pos == 'interior' or (idx == 0 if pos == 'low' else idx == degree)
                   for idx,degree,pos in zip(indices,degrees,positions)):
                candidates.append(value)
        if not candidates or min(candidates) < 0 or max(candidates) == 0:
            return False
    return True


axes = []
for axis in range(3):
    cuts = sorted({edge for intervals,_ in boxes for edge in intervals[axis]})
    axes.append(sorted((cuts[1:] if axis==2 else cuts[1:-1]) + [(lo+hi)/2 for lo,hi in zip(cuts, cuts[1:])]))
count = 0
for point in product(*axes):
    for i,(intervals,_) in enumerate(boxes):
        if not all(lo <= x <= hi for x,(lo,hi) in zip(point,intervals)):
            continue
        face = tuple('low' if x == lo else 'high' if x == hi else 'interior'
                     for x,(lo,hi) in zip(point,intervals))
        if positive_on_face(i,face):
            break
    else:
        raise AssertionError(('Missing strict certificate on stratum',point))
    count += 1
print(f'{count} relatively open strata cover the cube with V=1 included, including internal shared faces.')
assert count==12586
