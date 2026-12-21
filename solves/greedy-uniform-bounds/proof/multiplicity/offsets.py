"""Necessary seventh offsets for the eighth term. No external files."""
from itertools import product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

A = ((12,), (6,6), (4,2,6), (9,3,3,3))
B = ((24,), (12,12), (18,6,12), (7,5,5,7))
indices = range(4)

def box(n):
    for a in range(n):
        for b in range(n-a):
            for c in range(n-a-b):
                for d in range(n-a-b-c):
                    yield a,b,c,d

class Lattice:
    def __init__(self, rows, scale=1):
        self.n = rows[0][0]*scale
        self.rows = [tuple(scale*i for i in row) for row in rows]
        self.lengths = tuple(row[-1] for row in self.rows)

    def reduce(self,z):
        x = list(z)
        for j in (3,2,1,0):
            row = self.rows[j]
            d,x[j] = divmod(x[j],row[j])
            for i in range(j):
                x[i] -= row[i]*d
        return tuple(x)

    def lengths_at_points(self):
        groups = {}
        for p in box(self.n):
            key = self.reduce(p)
            groups.setdefault(key,[]).append(self.n-sum(p))
        return {c:sorted(v,reverse=True) for c,v in groups.items()}

def impossible(rows,lo,hi):
    # r dot (u,1) <= 0 for every r, lo <= 2*u <= hi.
    # Use nonstrict Fourier-Motzkin elimination on a closed box.
    forms = set(rows)
    for i in indices:
        forms.add(tuple(2*int(i==j) for j in indices)+(-hi[i],))
        forms.add(tuple(-2*int(i==j) for j in indices)+(lo[i],))
    for d in (4,3,2,1):
        # Normalize the positive multiple of each normal. For the same
        # direction keep just the inequality with greatest constant.
        tight = {}
        for r in forms:
            g = gcd(*r[:-1])
            if g==0:
                if r[-1]>0:return True
                continue
            normal = tuple(x//g for x in r[:-1])
            if normal in tight:
                a,b = tight[normal]
                if r[-1]*b<=a*g:continue
            tight[normal] = r[-1],g
        def cost(i):
            return sum(k[i]<0 for k in tight)*sum(k[i]>0 for k in tight)
        i = min(range(d),key=cost)
        pos,neg,forms = [],[],set()
        for a,(z,g) in tight.items():
            row = tuple(x*g for x in a)+(z,)
            v = row[i]
            rest = row[:i]+row[i+1:]
            if v>0:pos.append((v,rest))
            elif v<0:neg.append((-v,rest))
            else:forms.add(rest)
        for p,u in pos:
            for q,v in neg:
                r = tuple(q*a+p*b for a,b in zip(u,v))
                if all(x==0 for x in r[:-1]) and r[-1]>0:return True
                forms.add(r)
    return any(row[0]>0 for row in forms)

def test1(L,h,wanted=None):
    # The target height is h/2 in scaled units.
    # Set -v=c+u modulo L, with c integral and 0<=u_i<=1.
    G = L.lengths_at_points()
    cells = {k:set() for k in product(*(range(m) for m in L.lengths))}
    keys=list(cells)
    if wanted is not None:cells={k:set() for k in wanted}
    # Step by a coordinate unit in the lattice quotient.
    step = [{k:L.reduce(k[:i]+(k[i]-1,)+k[i+1:]) for k in keys} for i in indices]
    top = max(map(len,G.values()))
    for f in product((0,1),repeat=4):
        S = [i for i in indices if f[i]]
        for a in range(1,top+1):
            # From each integer origin b select a points from layer 0.
            # Moving back by k on S means layer 1 uses e_i=k_i-u_i
            # on S, zero elsewhere. Its cost before fractions is sum(k).
            table = {b:sum(z[:a]) for b,z in G.items() if len(z)>=a}
            for i in S:
                table = {step[i][b]:d-1 for b,d in table.items()}
            # Propagate any extra backwards steps. Only positive scores
            # can help since |S| <= 4 and h/2 >= 4 here.
            queue = [[] for _ in range(L.n+1)]
            for b,v in table.items():
                if v>0:queue[v].append(b)
            for v in range(L.n,1,-1):
                for b in queue[v]:
                    if table[b]!=v:continue
                    for i in S:
                        c = step[i][b]
                        if table.get(c,0)<v-1:
                            table[c] = v-1
                            queue[v-1].append(c)
            slope = tuple(2 if j else -2*a for j in f)
            lo = sum(min(0,x) for x in slope)
            hi = sum(max(0,x) for x in slope)
            for c,val in table.items():
                if c not in cells:continue
                z = 2*val-h
                if z+lo>0:del cells[c]
                elif z+hi>0:cells[c].add(slope+(z,))
    left = {c:v for c,v in cells.items() if not impossible(v,(0,)*4,(2,)*4)}
    print('lower',h,'/',2*L.n,'cells',prod(L.lengths) if wanted is None else len(wanted),'after one inequality',
          len(cells),'after elimination',len(left),flush=True)
    return left

def test2(L,h,first):
    # Use the same test with one point in layer 2. Write 2*u=t+y where
    # t has entries 0,1 and y has entries between 0 and 1.
    pieces = []
    for c,rows in first.items():
        for shift in product((0,1),repeat=4):
            if impossible(rows,shift,tuple(t+1 for t in shift)):continue
            k = L.reduce(2*x+y for x,y in zip(c,shift))
            pieces.append((k,shift,rows,c))
    targets = set(k for k,shift,rows,c in pieces)
    print('half cells',len(pieces),'targets',len(targets),flush=True)
    second = test1(L,h*2,targets)
    count = 0
    out=[]
    for k,shift,rows,c in pieces:
        if k not in second:continue
        # Substitute y=2*u-shift into the new rows and combine.
        new = {tuple(2*x for x in r[:-1])+(r[-1]-sum(x*t for x,t in zip(r,shift)),)
               for r in second[k]}
        count += 1
        if not impossible(rows|new,shift,tuple(t+1 for t in shift)):out.append((c,shift,rows|new))
    print("tested",count,"possible closed",len(out),flush=True)
    return out

# Closed cells at the minimum. Retain all vertices as homogeneous
# integer coordinates. Give each constraint a distinct incidence bit.
from fractions import Fraction as F
from itertools import combinations
from math import lcm

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def vertices(s,R):
    # The variables here are twice the fractional coordinates.
    W = [(p+(1,),sum(1<<(2*i+p[i]-s[i]) for i in indices))
         for p in product(*((k,k+1) for k in s))]
    for bit,r in enumerate(sorted(R),8):
        row=r[:-1]+(2*r[-1],)
        z=[dot(x,row) for x,m in W]
        if max(z)<=0:continue
        V=[(x,m if a<0 else m|(1<<bit))
           for (x,m),a in zip(W,z) if a<=0]
        for i,((x,m),a) in enumerate(zip(W,z)):
            if a>=0:continue
            for j,((y,n),b) in enumerate(zip(W,z)):
                if b<=0:continue
                # Two vertices form an edge when the smallest face
                # containing them has no third vertex.
                if any(k!=i and k!=j and (h&m&n)==(m&n)
                       for k,(w,h) in enumerate(W)):continue
                q=tuple(b*u-a*v for u,v in zip(x,y))
                d=gcd(*q)
                V.append((tuple(u//d for u in q),(m&n)|(1<<bit)))
        assert V
        W=V
    return [tuple(F(u,x[-1]) for u in x[:-1]) for x,m in W]

P = ((1,1,4,2),(8,0,5,1))
Q = (((30,3,15,9), (31,3,14,9), (F(61,2),F(5,2),F(29,2),F(19,2))),
     ((43,3,18,11),(44,2,18,11)), ((46,5,19,11),(47,5,19,10)))

def contained(L,V,shapes):
    for shape in shapes:
        for p in shape:
            t=tuple(a-b for a,b in zip(V[0],p))
            if any(x%1 for x in t) or any(L.reduce(t)):continue
            if all(tuple(a-b for a,b in zip(x,t)) in shape for x in V):
                return True
    return False

def ranges():
    for typ,(b,h) in enumerate([(A,8),(B,15)]):
        L=Lattice(b)
        groups=test2(L,h,test1(L,h))
        shape=Q if typ else [(x,) for x in P]
        lattice=Lattice(b,typ+1)
        total=0
        for c,s,R in groups:
            # Vectors -c-u in the units 12 or 48.
            F0=F(typ+1,2)
            V=[tuple(-(2*a+b)*F0 for a,b in zip(c,u)) for u in vertices(s,R)]
            assert V and contained(lattice,V,shape)
            total+=len(V)
        print("contained",len(groups),"cells,",total,"vertices")
        assert (len(groups),total)==[(32,32),(84,97)][typ]

# Split each shape along the hyperplanes on which two layers can
# tie in a coordinate. The two smaller shapes are degenerate triangles.
basis=tuple(tuple(2*i for i in row) for row in B)
def divide(p):
    out=set()
    forms=[(1,0,0),(0,1,0),(1,1,1)]
    for i in indices:
        r=gcd(*(row[i] for row in basis[i:]))
        x,y,z=p[0][i],p[1][i],p[-1][i]
        if x==y==z:continue
        for d in (1,2,3):
            for t in range(min(x,y,z)*d//r, max(x,y,z)*d//r+1):
                forms.append((y-x,z-x,F(t*r,d)-x))
    for (a,b,c),(d,e,f) in combinations(forms,2):
        D=a*e-b*d
        if not D:continue
        u,v=F(c*e-b*f,D),F(a*f-c*d,D)
        if min(u,v,1-u-v)<0:continue
        out.add(tuple(a+(b-a)*u+(c-a)*v for a,b,c in zip(p[0],p[1],p[-1])))
    return sorted(out)

def equal(v):
    # Enumerate every maximum translate by fixing the minimum
    # coordinate, from last to first. Retain points with zero length.
    D=lcm(*(x.denominator for x in v))
    V=tuple(int(x*D) for x in v)
    H=48*D
    ties=set()
    def sweep(W,i):
        if i<0:
            z=sum(room for j,x,room in W)
            assert z<=H
            if z==H and any(j>0 for j,x,room in W):
                A=[]
                for k in indices:
                    q=[(x[k]*D+j*V[k],j) for j,x,room in W]
                    low=min(a for a,j in q)
                    A.append({j for a,j in q if a==low})
                ties.update(product(*A))
            return
        grid=basis[i][i]*D
        W1=[(j,x,L,x[i]*D+j*V[i]) for j,x,L in W]
        for t in {p%grid for j,x,L,p in W1}:
            W2=[]
            for j,x,L,p in W1:
                k=-((p-t)//grid)
                z=p-t+k*grid
                while z<=L:
                    y=tuple(x[h]+k*basis[i][h] for h in range(i+1))+x[i+1:]
                    W2.append((j,y,L-z))
                    k+=1
                    z+=grid
            if W2:sweep(W2,i-1)
    sweep([(j,(0,)*4,H-j*15*D) for j in range(4)],3)
    return ties

def select():
    endpoints={x for p in Q for x in p[:2]}
    directions=((1,0,-1,0),(-1,1,1,-1),(1,0,0,-1))
    count=removed=0
    for shape in Q:
        for v in divide(shape):
            ties=equal(v)
            count+=1
            if v in endpoints:continue
            def ok(d):
                return sum(d)==0 and all(dot(d,j)<=0 for j in ties)
            assert any(ok(d) for d in directions) or (
                ok((1,-1,0,0)) and ok((-1,1,0,0)))
            removed+=1
    assert (count,removed)==(13,7)
    print("tie subdivision",count,"vertices,",removed,"removed")

if __name__=="__main__":
    ranges()
    select()
