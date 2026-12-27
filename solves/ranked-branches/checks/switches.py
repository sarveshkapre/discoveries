"""A rational lower bound for three switches of adjacent children.

Each cell carries probability mass. No conditional means are formed by
division. The final sum uses all ordered pairs, including the diagonal.
"""
from fractions import Fraction as Q

from jumps import tables
from ranks import bracket
from shapes import N, S, shapes

SCALE = 10**14


def outward(box):
    """Outward rounding in units of 1/SCALE for a nonnegative quantity."""
    assert 0 <= box.lo <= box.hi
    return box.lo*SCALE//1, -((-box.hi*SCALE)//1)


def gain(classes, table):
    """Enclose the four terms in the difference after a swap.

    For shape classes i,j and jump moments A,B the signed vector is
    D = A p_j X_i - B p_i X_j. Here X_i includes the mass p_i.
    The extra reward for independent cells is the positive part of
    -D dot D'. Expand this before rounding to keep each factor positive.
    """
    rows = [row[1:] for row in classes]
    dots = [[outward(sum(x*y for x, y in zip(u, v))) for v in rows] for u in rows]
    mass = [outward(row[0]) for row in classes]
    jumps = [(outward(a), outward(b)) for a, b in table]
    # First two terms add, last two subtract.
    weights = [(b[0]*c[0], a[0]*d[0], a[1]*c[1], b[1]*d[1])
               for a, b in jumps for c, d in jumps]
    result = 0
    for i, (p, P) in enumerate(mass):
        for j, (q, Qj) in enumerate(mass):
            for k, (r, R) in enumerate(mass):
                for l, (s, S1) in enumerate(mass):
                    pos1 = p*s*dots[j][k][0]
                    pos2 = q*r*dots[i][l][0]
                    neg1 = Qj*S1*dots[i][k][1]
                    neg2 = P*R*dots[j][l][1]
                    for u, v, w, z in weights:
                        value = u*pos1 + v*pos2 - w*neg1 - z*neg2
                        if value > 0:
                            result += value
    # Two jump moments, two class probabilities and a dot product.
    return Q(result, SCALE**5)


def run():
    score = bracket(S, N, 18, 48)[0]**2
    print(f'Base for {N} children and {N} grandchildren per child >= {score*10**8//1}/10^8')
    assert score > Q('0.99521061')
    cells = shapes()
    for rank, table in tables():
        change = gain(cells, table)
        assert change > {1: Q('.00393221'), 3: Q('.00084690'), 5: Q('.00017974')}[rank]
        score += change
        print(f'Pair {rank},{rank+1} adds at least {change*10**8//1}/10^8', flush=True)
    assert score > Q('1.00016947')
    print(f'Total lower bound {score*10**8//1}/10^8 > 1 at s = {S}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    run()
