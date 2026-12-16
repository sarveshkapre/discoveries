"""Generate all rational affine strata where expanded powers collide in the five-endpoint chart."""
from fractions import Fraction
from itertools import combinations

# Coordinates are the shared leaf ratio and both endpoints of the isolated pair.
O, A, R, B, C = (tuple(Fraction(j == i) for j in range(4)) for i in (-1, 3, 0, 1, 2))
INPUTS = (O, A, R, B, C)
ARMS = ((O, A), (O, R), (B, C))
NODES = {tuple((3-j)*a+j*b for a, b in zip(u, v)) for u, v in ARMS for j in range(4)}


def reduce_rows(rows):
    mat = [list(row) for row in rows]
    rank = 0
    for col in range(3):
        pivot = next((j for j in range(rank, len(mat)) if mat[j][col]), None)
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        mat[rank] = [v / mat[rank][col] for v in mat[rank]]
        for j, row in enumerate(mat):
            if j != rank:
                mat[j] = [a-row[col]*b for a,b in zip(row, mat[rank])]
        rank += 1
    if any(row[3] for row in mat[rank:]):
        return None
    return tuple(map(tuple, mat[:rank]))


def restrict(v, flat):
    for row in flat:
        i = next(j for j in range(3) if row[j])
        v = tuple(a-v[i]*b for a,b in zip(v,row))
    return v


def ten_class(flat):
    slots = [[restrict(tuple((3-j)*a+j*b for a,b in zip(u,v)),flat) for j in range(4)]
             for u,v in ARMS]
    for i,k in combinations(range(3),2):
        for j in range(4):
            for l in range(4):
                if (i,j,k,l)==(0,0,1,0) or slots[i][j]!=slots[k][l]:
                    continue
                if k==1:
                    return "connected",min(j,l),max(j,l)
                return "isolated",j,min(l,3-l)
    raise AssertionError("missing extra collision")


def strata():
    planes = {reduce_rows([tuple(a-b for a,b in zip(u,v))]) for u,v in combinations(NODES,2)}
    planes.discard(None)
    flats = set(planes)
    for p,q in combinations(planes,2):
        flat = reduce_rows(p+q)
        if flat:
            flats.add(flat)
    result = []
    for flat in sorted(flats):
        if len(set(restrict(v,flat) for v in INPUTS)) != 5:
            continue
        n = len(set(restrict(v,flat) for v in NODES))
        if n < 9:
            continue
        pivots = {next(j for j in range(3) if row[j]) for row in flat}
        free = [j for j in range(3) if j not in pivots]
        def expr(v):
            v = restrict(v,flat)
            return '('+'+'.join([str(v[3])]+[f'({v[j]})*{t}' for j,t in zip(free,'xy') if v[j]])+')'
        result.append((n,len(free),tuple(map(expr, INPUTS[2:])),ten_class(flat) if n==10 else None))
    return sorted(result)


if __name__=='__main__':
    from collections import Counter
    result = strata()
    print(Counter((n,d) for n,d,_,_ in result))
