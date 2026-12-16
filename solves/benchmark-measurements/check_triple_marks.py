"""Independent finite moment certificates and an exhaustive nonexchangeable geometric control."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
import json


def binomial_load(weight):
    # The centered-binomial eta=2 coordinate is nonzero with probability 5/8.
    mass = Q(3,8)**768
    total = mass
    for i in range(weight):
        mass *= Q(5*(768-i),3*(i+1))
        total += mass
    return (2**256)*total


def four_node(m,p,k):
    # Isolate the last mass by evaluating j(j-2)(j-k). Then use j(j-2).
    a,b,c = m*p,m*(m-1)*p**2,m*(m-1)*(m-2)*p**3
    last = (c+(1-k)*b+(k-1)*a)/(m*(m-2)*(m-k))
    wk = (b-a-m*(m-2)*last)/(k*(k-2))
    w2 = (a-k*wk-m*last)/2
    w = {0:1-w2-wk-last,2:w2,k:wk,m:last}
    assert min(w.values())>=0
    for r in range(4):
        assert sum(z*comb(i,r) for i,z in w.items())==comb(m,r)*p**r
    return w


def uniform_miss(m,j):
    if j>m//2:
        return Q(0)
    return prod(Q(m//2-i,m-i) for i in range(j))


def geometry(m,p):
    w = four_node(m,p,4)
    perm = (1-w[0])/m
    uniform = perm+(1-Q(1,m))*sum(z*(1-uniform_miss(m,j)) for j,z in w.items())
    plane_miss = Q(m//4-1,2*(m-1))
    structured = uniform-(1-Q(1,m))*w[4]*(plane_miss-uniform_miss(m,4))
    return structured,uniform


def small_geometry():
    m,p = 8,Q(1,4)
    points = range(m)
    planes = {frozenset((x,y,z,x^y^z)) for x,y,z in combinations(points,3)}
    halves = [frozenset(x for x in points if (u&x).bit_count()%2==bit)
              for u in range(1,m) for bit in (0,1)]
    weights = four_node(m,p,4)
    def run(four_sets):
        subsets = {0:[frozenset()],2:list(map(frozenset,combinations(points,2))),
                   4:four_sets,m:[frozenset(points)]}
        law = {s:weights[j]/len(group) for j,group in subsets.items() for s in group}
        for size in (1,2,3):
            for a in combinations(points,size):
                assert sum(w for s,w in law.items() if s.issuperset(a))==p**size
        return sum(w*(Q(bool(s),m)+Q(m-1,m)*sum(bool(h&s) for h in halves)/len(halves))
                   for s,w in law.items())
    structured,uniform = run(planes),run(list(map(frozenset,combinations(points,4))))
    assert (structured,uniform)==geometry(m,p) and structured<uniform
    # Check pairwise uniformity by sampling two ordered slots, including the permutation branch.
    pairs = Counter()
    for h in halves:
        entries = [i for i in h for _ in range(2)]
        for i,j in permutations(range(m),2):
            pairs[entries[i],entries[j]] += Q(m-1,m*len(halves)*m*(m-1))
    for i,j in permutations(points,2):
        pairs[i,j]+=Q(1,m*m*(m-1))
    assert len(pairs)==m*m and set(pairs.values())=={Q(1,m*m)}
    return {'labels':m,'planes':len(planes),'structured':str(structured),'shuffled':str(uniform)}


def vertex_grid(mu):
    # Enumerate distributions with a specified mean directly, independently of the secant proof.
    best = None
    count = 0
    mean_j = 1+mu
    for k in range(2,29):
        prob = Q(1,k-1)
        values = {j:(1-prob*(1-Q(1,k))**min(j,3))/j for j in range(1,50)}
        for lo,hi in product((1,2),range(3,50)):
            objective = ((hi-mean_j)*values[lo]+(mean_j-lo)*values[hi])/(hi-lo)
            if best is None or objective<best[0]:
                best = objective,k,lo,hi
            count+=1
    opt = min((11-2*mu)/24,(80-17*mu)/162)
    assert best[2:]==(2,3) and best[0]==opt and best[1]==(2 if mu<=Q(23,14) else 3)
    return count


def study():
    m = 2**256
    load = binomial_load(225)
    mu = load*(1-Q(1,m))
    # A deliberate outward rounding of the two error sums, independent of the primary routine.
    clip = 2**42
    cap = Q(38,25)
    spectral = (cap + 3*cap**2*clip/2 + 5*cap**3*clip**2/6) / (2**128)
    clipped = (cap + cap**2 + cap**3/2)/clip
    lower = load*(11-2*mu)/24 - spectral-clipped
    w = four_node(m,load/m,3)
    upper = 1-w[0]-(1-Q(1,m))*(w[2]*uniform_miss(m,2)+w[3]*uniform_miss(m,3))
    assert cap>load and Q(502238264097,10**12)<lower<=upper<Q(502238264100,10**12)
    assert binomial_load(224)<Q(1,2)
    structured,uniform = geometry(m,load/m)
    assert upper<structured<uniform
    return {'independent_lower':float(lower),'independent_witness':float(upper),
            'load_vertices_checked':sum(vertex_grid(x) for x in
                                        (Q(5,4),Q(3,2),Q(151,100),Q(8,5),Q(23,14),Q(17,10),Q(19,10))),
            'small_exhaustive':small_geometry(),'rank_three_control':{'affine_planes':float(structured),
            'shuffled_planes':float(uniform),'absolute_difference':float(uniform-structured)}}


if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    print(json.dumps(study(),indent=2))
