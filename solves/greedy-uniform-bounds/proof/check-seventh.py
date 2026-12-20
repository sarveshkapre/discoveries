"""Seventh-term bounds for increasing multiplicity, Section 11 of effective.tex.

Use only Python integers. All arrays and all inequalities are recomputed
from the two lattices in the article. No certificate files are required.
"""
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

    def upper(self,v,t):
        # At integral scale, rounding a common translate down only adds room.
        n = self.n
        sums = {}
        for j in range(1+(n-1)//t):
            for p in box(n-j*t):
                key = self.reduce(x-j*y for x,y in zip(p,v))
                sums[key] = sums.get(key,0)+n-j*t-sum(p)
        m = max(sums.values())
        print('upper',t,n,'nonempty',len(sums),'maximum',m,
              'at',sum(r==m for r in sums.values()),'cosets',flush=True)
        return (m,len(sums),sum(r==m for r in sums.values()))

    def lengths_at_points(self):
        groups = {}
        for p in box(self.n):
            key = self.reduce(p)
            groups.setdefault(key,[]).append(self.n-sum(p))
        return {c:sorted(v,reverse=True) for c,v in groups.items()}

def impossible(rows,lo,hi):
    # r dot (u,1) < 0 for every r, lo <= 2*u <= hi.
    # Any strict solution on the closed box can be moved to its interior.
    # Use exact Fourier-Motzkin elimination. Include the open box explicitly.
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
                if r[-1]>=0:return True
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
                if all(x==0 for x in r[:-1]) and r[-1]>=0:return True
                forms.add(r)
    return any(row[0]>=0 for row in forms)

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
                if z+lo>=0:del cells[c]
                elif z+hi>=0:cells[c].add(slope+(z,))
    left = {c:v for c,v in cells.items() if not impossible(v,(0,)*4,(2,)*4)}
    print('lower',h,'/',2*L.n,'cells',prod(L.lengths) if wanted is None else len(wanted),'after one inequality',
          len(cells),'after elimination',len(left),flush=True)
    expected = { (12,8):(1296,57,0), (24,15):(24192,466,56), (24,30):(195,19,16) }
    assert (prod(L.lengths) if wanted is None else len(wanted),len(cells),len(left)) == expected[L.n,h]
    return left

def test2(L,h,first):
    # Use the same test with one point in layer 2. Write 2*u=t+y where
    # t has entries 0,1 and y has entries between 0 and 1.
    pieces = []
    for c,rows in first.items():
        for shift in product((0,1),repeat=4):
            if impossible(rows,shift,tuple(t+1 for t in shift)):continue
            k = L.reduce(2*x+y for x,y in zip(c,shift))
            pieces.append((k,shift,rows))
    targets = set(k for k,shift,rows in pieces)
    print('half cells',len(pieces),'targets',len(targets),flush=True)
    assert len(pieces)==len(targets)==195
    second = test1(L,h*2,targets)
    count = 0
    for k,shift,rows in pieces:
        if k not in second:continue
        # Substitute y=2*u-shift into the new rows and combine.
        new = {tuple(2*x for x in r[:-1])+(r[-1]-sum(x*t for x,t in zip(r,shift)),)
               for r in second[k]}
        count += 1
        assert impossible(rows|new,shift,tuple(t+1 for t in shift)),(k,shift)
    assert count==16
    print('joint systems',count,'all excluded',flush=True)

if __name__=='__main__':
    assert not test1(Lattice(A),8)
    T = Lattice(B)
    test2(T,15,test1(T,15))
    assert Lattice(A).upper((8,0,5,1),4)==(12,988,24)
    assert Lattice(A).upper((1,1,4,2),4)[0]==12
    assert Lattice(B,2).upper((31,3,14,9),15)==(48,226370,13)
    # Controls. One unit less makes each placement fail.
    assert Lattice(A).upper((8,0,5,1),3)[0]>12
    assert Lattice(B,2).upper((31,3,14,9),14)[0]>48
    print('Seventh heights 1/3 and 5/16 verified. Both lowered placements rejected.')
