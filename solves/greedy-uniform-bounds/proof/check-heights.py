"""The two exact leading coefficients at six, for g at least 2.

Python 3.10 or newer, standard library only, assertions enabled.
All coordinates are in units of 1/(24g). An affine pair (a,b) denotes
a*g+b. The Ray class handles nonnegative affine progressions exactly.
The upper and lower calculations use different enumerations.
"""
from typing import NamedTuple
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Entries are (X,Y,Z,T,U). The height is T. The phase U is read modulo 24.
ORDINARY = [
    (0,0,0,0,0), (-6,0,-6,12,18), (0,0,-24,24,12),
    (0,-6,0,6,18), (0,0,-12,12,12), (6,6,-6,6,0),
    (0,0,0,0,12), (-6,0,-6,12,6), (0,0,-24,24,0),
    (6,6,-6,6,0), (12,12,-12,12,0), (-6,0,-6,12,6)]
EXCEPTIONAL = [
    (0,0,0,0,0), (5,-5,-5,5,0), (4,-4,-4,4,12),
    (9,-9,-9,9,0), (4,-4,-4,4,8), (1,2,-1,4,21),
    (0,0,0,0,0), (5,-5,-11,11,0), (4,-4,-4,4,0),
    (3,-3,-3,3,0), (2,-2,-2,2,0), (7,-4,-7,10,21)]
# n,P,Q,a,b,c,H in the paper. We test both limiting orientations below.
BASE = [(12,4,2,9,3,3,3), (24,18,6,7,5,5,7), (24,18,6,5,7,5,7)]

def trial(b,r):
    return (EXCEPTIONAL if b else ORDINARY)[r%12]

def old(b,r):
    # Corrections to 24g(p,q), phases of the half-step and fifth row.
    eta = r%2
    if not b:
        d = -8*(r%3)+12*(r%6==5)
        return d,-d,12*eta,0
    d = 0 if not eta else (6 if r%4==1 else 18)
    return d,d,12*eta,(12 if eta else -6*r%24)

def add(*v):
    return tuple(map(sum,zip(*v)))

def mul(m,v):
    return tuple(m*x for x in v)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

class Excess(AssertionError):
    pass

class Split(Exception):
    pass

class Ray(NamedTuple):
    x: int
    d: int = 0

    def __neg__(self):
        return Ray(-self.x,-self.d)

    def __add__(self,y):
        if isinstance(y,int):
            return Ray(self.x+y,self.d)
        return Ray(self.x+y.x,self.d+y.d)
    __radd__ = __add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,k):
        assert isinstance(k,int)
        return Ray(k*self.x,k*self.d)
    __rmul__ = __mul__

    def __floordiv__(self,k):
        assert isinstance(k,int) and k>0 and self.d%k==0
        return Ray(self.x//k,self.d//k)

    def sign(self):
        if self.d and self.d*self.x<=0:
            raise Split
        return int(self.x>0)-int(self.x<0)

    def remainder(self,h):
        assert h.sign()>0
        r = self - h*(self.x//h.x)
        assert r.sign()>=0 and (h-r).sign()>0
        return r

def data5(g,kind):
    # Coordinates of the projected generator in half-steps of 1/g.
    if g.x==2:
        assert not g.d
        return Ray(1+2*kind),Ray(1)
    if not kind:
        p=2*(g//3)+int(g.x%6==5)
        return p,g-p
    q=g//2 if g.x%2==0 else 2*((g+1)//4)+1
    return g+q,q

ORIGIN={(0,0,0),(0,1,0),(0,0,1),(0,-1,2)}
def patterns(g,kind):
    p,q=data5(g,kind)
    if not kind:
        choices=[
            ORIGIN|{(1,0,0)},
            {(0,0,0),(1,0,-1)},
            {(0,0,0),(0,-1,1),(1,-1,0)}]
    else:
        choices=[{(0,0,0),(1,0,-1)},{(0,0,0),(1,-1,0)}]
        if g.x%2==0:
            choices.extend([ORIGIN|{(2,-1,-1)},
                            {(0,0,0),(0,-1,1),(1,-1,0)}])
    offsets={((g*l-p*i).remainder(2*g),(-q*j).remainder(g))
             for i,j,l in product(range(3),range(3),range(2))}
    counts=0
    for x,y in offsets:
        V=[]
        for s in range(3):
            # For Y in [0,2g], k is between -2 and 2.
            for k in range(-2,3):
                Y=y+s*q+k*g
                if Y.sign()<0 or (Y-(2-s)*g).sign()>0:continue
                for i in range(-4,3):
                    X=x+s*p+k*g+2*i*g
                    L=(2-s)*g-X-Y
                    if X.sign()>=0 and L.sign()>=0:
                        V.append((s,i,k,X,Y,L))
        if not V or min(r[0] for r in V)>0 or max(r[0] for r in V)==0:continue
        if any(all(v[j].sign() for v in V) for j in (3,4)):continue
        if {v[:3] for v in V} not in choices:
            # The closed count is an overestimate, independent of phases.
            assert (sum(r[-1]//2+1 for r in V)-g).sign()<=0,(g,kind,V)
        counts+=1
    return counts

def lifts(rows,h,H):
    # Subtract a common offset and lift into [0,H] with spacing h.
    for origin in {a for a,indices in rows}:
        V=[]
        for a,indices in rows:
            b=a-origin
            v=b.remainder(h)
            k=-(b.x//h.x)
            assert v==b+k*h
            while (v-H).sign()<=0:
                V.append((v,indices+(k,)))
                v+=h
                k+=1
        yield V

def testsix(g,kind,W,bad=None):
    # W in units of 1/(24g), first coordinate last, height fourth.
    X,Y,Z,T,U=W
    E=12*(g.x%2)
    F=(12 if g.x%2 else (-6*g.x)%24) if kind else 0
    if g.x==2:F=12
    p,q=data5(g,kind)
    P,Q=12*p,12*q
    H=24*g
    if (4*T-H).sign()<0:raise Excess("pair test")
    tests=0
    for zlist in lifts([(j*Z,(j,)) for j in range(4)],12*g,H):
        ys=[(j*Y+k*Q,(j,k,z)) for z,(j,k) in zlist if (H-z-j*T).sign()>=0]
        if not any(j==0 for _,(j,k,z) in ys):continue
        for ylist in lifts(ys,12*g,H):
            xs=[(j*X+k*P+l*12*g,(j,k,l,z,y))
                for y,(j,k,z,l) in ylist if (H-z-j*T-y).sign()>=0]
            if not any(j==0 for _,(j,*_) in xs):continue
            for xlist in lifts(xs,H,H):
                S=[]
                for x,(j,k,l,z,y,i) in xlist:
                    L=H-x-y-z-j*T
                    if L.sign()<0:continue
                    S.append((j,x,y,z,L,(j*U+k*F+l*E)%24))
                if not any(j==0 for j,*_ in S):continue
                if not any(j>0 for j,*_ in S):continue
                for boundary in (False,True):
                    for anchor in {r[5] for r in S if not boundary or not r[0]}:
                        active=[]
                        total=Ray(0)
                        for j,x,y,z,L,v in S:
                            off=(v-anchor)%24
                            if boundary and j and bad is not None:
                                # For small g we need the full strict margin in
                                # every coordinate in a later layer.
                                if not x.x or not y.x or not z.x:continue
                                if not off:off=24
                            n=(L-off+23+int(boundary and j==0))//24
                            if n.sign()>0:
                                total+=n
                                active.append((j,x,y,z))
                        if not any(j for j,*_ in active):continue
                        if not any(j==0 for j,*_ in active):continue
                        if boundary and any(not any(r[0]==0 and r[i].sign()==0
                                                     for r in active) for i in (1,2,3)):
                            continue
                        if (total-g).sign()>0:
                            if bad is None:
                                raise Excess((g,kind,W,S,active,anchor,boundary,total))
                            assert boundary and total.x==g.x+1 and anchor==0
                            bad.add((g.x,kind,tuple(sorted((j,x.x,y.x,z.x)
                                                       for j,x,y,z in active))))
                        tests+=1
    return tests

SMALL = {
    (2,0):(36,12,0,24,12), (2,1):(12,12,0,24,12),
    (3,0):(-18,12,18,24,18),
    (4,0):(-16,32,16,32,16), (4,1):(-36,-12,36,36,12),
    (5,0):(-24,36,24,36,0), (5,1):(-33,-27,21,39,12),
    (6,0):(-36,36,36,36,12), (6,1):(-30,-42,30,42,0),
    (7,0):(36,-42,36,54,18), (7,1):(-44,-38,36,50,10),
    (8,0):(-36,60,36,60,12), (8,1):(-36,-60,36,60,12)
}
EXTRA = {
    **SMALL,
    (9,1):(-62,-44,42,68,10),
    (11,1):(64,62,60,78,6),
    (14,0):(-64,104,64,104,16),
    (15,1):(-102,-78,72,108,12)
}

def candidate(g,b):
    if (g.x,b) in EXTRA:
        if g.d: raise Split
        *coords,u=EXTRA[g.x,b]
        return (*map(Ray,coords),u)
    n,p,q,a,c,d,t=BASE[b]
    X,Y,Z,T,U=trial(b,g.x)
    return (24//n*a*g+X,24//n*c*g+Y,24//n*d*g+Z,24//n*t*g+T,U)

def check(g):
    ans=sum(patterns(g,b) for b in range(2))
    m=sum(testsix(g,b,candidate(g,b)) for b in (0,1))
    return ans,m

def run():
    counts=Counter()
    for a in range(9,33):
        g=a
        while True:
            try:
                n,m=check(Ray(g,24))
                counts['rays']+=1
                break
            except Split:
                n,m=check(Ray(g))
                counts['singletons']+=1
                counts['fifth']+=n
                counts['sixth']+=m
                g+=24
                assert g<1000
        counts['fifth']+=n
        counts['sixth']+=m
        counts['last']=max(g,counts['last'])
    print(counts)
    bad=set()
    n=0
    for g,b in SMALL:
        n+=testsix(Ray(g),b,candidate(Ray(g),b),bad)
    assert bad=={
        (4,0,((0,0,48,48),(0,24,72,0),(0,48,0,48),(0,72,24,0),(1,8,8,16))),
        (7,1,((0,0,0,168),(0,48,48,0),(1,4,10,36)))
    }
    print(n,'small tests, two boundary configurations.')

# Lower calculation. Linear forms have coefficients in the order
# (X,Y,Z,T,U,1), and always mean "at most zero".
def contacts(b):
    n,P,Q,a,b0,c,H = BASE[b]
    tables = {}
    for j in range(n//H+1):
        for z in range(n-j*H+1):
            k,K = divmod(z-j*c,n//2)
            for y in range(n-j*H-z+1):
                l,L = divmod(y-j*b0-k*Q,n//2)
                for x in range(n-j*H-z-y+1):
                    i,I = divmod(x-j*a-k*P-l*(n//2),n)
                    rem = n-j*H-z-y-x
                    tables.setdefault((I,L,K),[]).append((j,(x,y,z),rem,l,k))
    return [sorted(v) for v in tables.values() if sum(t[2] for t in v)==n
            and min(t[0] for t in v)==0<max(t[0] for t in v)]

def groups(b,r,keys,radius):
    dp,dq,e,f = old(b,r)
    n = BASE[b][0]
    for key in keys:
        # Only necessary conditions are needed for the lower bound.
        # Always take the positive rows. Try every subset of the others.
        positive = [row for row in key if row[2]]
        zero = [row for row in key if not row[2]]
        for mask in range(1<<len(zero)):
            rows = positive+[row for i,row in enumerate(zero) if mask>>i&1]
            if not any(row[0] for row in rows):
                continue
            if any(row[2]==n for row in rows) and sum(row[0]==0 for row in rows)>1:
                continue
            mins = [set() for _ in range(3)]
            strings = []
            for j,p,room,l,k in rows:
                delta = (k*dp,k*dq,0)
                for axis in range(3):
                    if p[axis]==0:
                        co = tuple(j*int(i==axis) for i in range(5))
                        mins[axis].add(co+(delta[axis],))
                assert (12*room)%n==0
                # g=12M+r. Length = 24*coef*M + form + common minimum.
                coef = 12*room//n
                form = (-j,-j,-j,-j,0,24*room*r//n-sum(delta))
                phase = (0,0,0,0,j,(k*f+l*e)%24)
                strings.append((coef,form,phase))
            # Even at g=36 a string with a positive base coordinate
            # cannot set a new minimum. Match it to a zero base entry.
            for axis in range(3):
                for j,p,room,l,k in rows:
                    if not p[axis]:
                        continue
                    c = (k*dp,k*dq,0)[axis]
                    loss = min(abs(j-v[axis])*radius+v[-1]-c
                               for v in mins[axis])
                    assert 36*24*p[axis] >= n*loss
            assert all(mins) and sum(a for a,_,_ in strings)==12
            offsets = sorted({add(*v) for v in product(*mins)})
            yield strings,offsets

def normalize(rows):
    # For a conjunction keep the strongest bound for each direction.
    keep = {}
    for r in rows:
        d = gcd(*r[:-1])
        if not d:
            if r[-1]>0:
                return None
            continue
        direction = tuple(x//d for x in r[:-1])
        if direction not in keep or r[-1]*gcd(*keep[direction][:-1])>d*keep[direction][-1]:
            f = gcd(*r)
            keep[direction] = tuple(x//f for x in r)
    return tuple(keep.values())

def eliminate(rows,i):
    plus = [r for r in rows if r[i]>0]
    minus = [r for r in rows if r[i]<0]
    return normalize([r for r in rows if r[i]==0]+[
        add(mul(-q[i],p),mul(p[i],q)) for p in plus for q in minus])

def minimum(rows,cap):
    trace = []
    todo = {0,1,2,4}
    system = normalize(rows)
    while system is not None and todo:
        def cost(i):
            return sum(r[i]>0 for r in system)*sum(r[i]<0 for r in system)
        k = min(sorted(todo),key=cost)
        trace.append((system,k))
        todo.remove(k)
        system = eliminate(system,k)
    if system is None:
        return None
    v = [0,0,0,0,0,1]
    for system,i in [(system,3)]+trace[::-1]:
        lo = max(Fraction(-dot(v,r),r[i]) for r in system if r[i]<0)
        hi = min(Fraction(-dot(v,r),r[i]) for r in system if r[i]>0)
        if hi<lo or (i==3 and lo>=cap):
            return None
        v[i] = lo
    den = lcm(*(x.denominator for x in v))
    point = tuple(int(den*x) for x in v)
    assert all(dot(point,r)<=0 for r in rows)
    return point

def obstacles(point,r,tests):
    den = 24*point[-1]
    for data,offsets in tests:
        lift = min(dot(point,q) for q in offsets)
        phases = [dot(point,p) for a,l,p in data]
        sizes = [dot(point,l)+lift for a,l,p in data]
        for anchor in sorted(set(phases)):
            counts = [(l-(p-anchor)%den+den-1)//den for l,p in zip(sizes,phases)]
            active = [i for i,(a,l,p) in enumerate(data) if a or counts[i]>0]
            excess = sum(counts[i] for i in active)-r-1
            if excess<0:
                continue
            # Retain g+1 points. Verify every retained count already
            # at the smallest g = 12*3+r on this progression.
            assert data[0][0]>0
            counts[0] -= excess
            assert sum(counts[i] for i in active)==r+1
            if any(3*data[i][0]+counts[i]<1 for i in active):
                continue
            E = [add(p,(0,0,0,0,0,-24*((phases[i]-anchor)//den)))
                 for i,(_,l,p) in enumerate(data)]
            # A legal point must satisfy at least one of these inequalities.
            rows = set()
            for i,k,q in product(active,active,offsets):
                form = add(data[i][1],q,E[k],mul(-1,E[i]),
                           (0,0,0,0,0,-24*(counts[i]-1)))
                assert dot(point,form)>0
                if any(form[:-1]):
                    d = gcd(*form)
                    rows.add(tuple(x//d for x in form))
            yield tuple(sorted(rows))

def lower(b,r,keys,cap):
    radius = cap + (old(b,r)[0]//3 if b else 0)
    tests = list(groups(b,r,keys,radius))
    rows = [(0,0,0,1,0,-cap),(0,0,0,0,1,-24),(0,0,0,0,-1,0)]
    # Integrating over the first coordinate gives initial linear bounds.
    for data,offsets in tests:
        if len(offsets)==1:
            rows.append(add(*(l for a,l,p in data),mul(len(data),offsets[0]),
                            (0,0,0,0,0,-24*r)))
    # Bound the corrections using the two- and three-string tests.
    for axis in range(3):
        for sign in (-1,1):
            rows.append(tuple(sign*(k==axis) for k in range(5))+(-radius,))
    def visit(system):
        v = minimum(system,cap)
        if v is None:
            return 1
        choices = list(obstacles(v,r,tests))
        if not choices:
            raise AssertionError(('unexcluded',b,r,cap,v))
        # Pick a short disjunction. Every child excludes v.
        branch = min(choices,key=lambda a:(len(a),-min((dot(v,q) for q in a),default=0),a))
        return 1+sum(visit(system+[q]) for q in branch)
    return visit(rows)


def check_tables():
    from pathlib import Path
    text = Path(__file__).with_name('effective.tex').read_text('ascii')
    text = text.split(r'\begin{theorem}\label{corrections}',1)[1]
    bounds = text.split(r'\end{array}',1)[0]
    for label,table in (('A_r',ORDINARY),('B_r',EXCEPTIONAL)):
        row = bounds.split(label+'&',1)[1].split('\\',1)[0]
        seq = [int(x) for x in row.strip().split('&')]
        assert seq==[v[3] for v in table]
        assert all(seq[p:]+seq[:p]!=seq for p in range(1,12))
    import re
    statement = text.split(r'\end{theorem}',1)[0]
    a = statement.split(r'\begin{array}',2)[-1]
    for b,label in enumerate(('a_g','b_g')):
        row=a.split(label+'&',1)[1].split('\\',1)[0]
        assert list(map(int,row.split('&')))==[
            SMALL[g,b if g!=3 else 0][3] for g in range(2,9)]
    replacements = re.findall(r'([ab])_\{?(\d+)\}?=(\d+)',statement)
    assert {(int(g),int(b=='b')):int(v) for b,g,v in replacements}=={
        k:v[3] for k,v in EXTRA.items() if k not in SMALL}
    tables=text.split(r'\label{twofinite}',1)[1].split(r'\end{array}',2)
    second=[[int(x) for x in l.split('\\',1)[0].split('&')]
            for l in tables[1].splitlines() if l and l[0].isdigit() and '&' in l]
    assert second==[[g,b,*v] for (g,b),v in EXTRA.items()]
    table=tables[0]
    rows = [[int(x) for x in l.split('\\',1)[0].split('&')]
            for l in table.splitlines() if l and l[0].isdigit() and '&' in l]
    assert rows==[[i]+list(a[:3]) + [a[4]] + list(b[:3]) + [b[4]]
                  for i,(a,b) in enumerate(zip(ORDINARY,EXCEPTIONAL))]

def main():
    check_tables()
    assert min(21+r[3]-s[3] for r,s in zip(EXCEPTIONAL,ORDINARY))>0
    run()
    nodes=0
    for b in range(3):
        keys=contacts(b)
        assert len(keys)==(6 if b else 14)
        for r in range(12):
            v=trial(b,r)
            nodes+=lower(b,r,keys,v[3])
    print('36 lower bounds,',nodes,'systems.')
    bad=0
    for g in range(9,36):
        for b in (0,1):
            X,Y,Z,T,U=candidate(Ray(g),b)
            try:
                testsix(Ray(g),b,(X,Y,Z,T-1,U))
            except Excess:
                bad+=1
            else:raise AssertionError(('unexpected success',g,b))
    print(bad,'lowered trials rejected.')

if __name__=='__main__':
    main()
