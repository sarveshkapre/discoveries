"""Check the Fano witness and identify a known hard submatrix after deleting any two rows."""
from itertools import combinations, permutations, product


def incidence(x, y):
    return sum(a*b for a,b in zip(x,y)) % 2 == 0


def circuit(x, y):
    # Wiring word 314. Only the third gate is read at the output.
    z = x | y
    a = bool(z & 1) and bool(z & 2)
    b = bool(z & 4) and (bool(z & 8) or a)
    return (bool(z & 16) or b) and (bool(z & 32) or a or b)


def main():
    vertices = [(1,a,b) for a,b in product(range(2),repeat=2)] + [(0,1,0),(0,1,1),(0,0,1)]
    rows = [33,5,34,6,36,16,9]
    cols = [36,8,5,34,6,33,16]
    tp, fp, fn = 0, 0, 0
    for i, p in enumerate(vertices):
        for j, line in enumerate(vertices):
            actual, predicted = incidence(p,line), circuit(rows[i],cols[j])
            tp += actual and predicted
            fp += predicted and not actual
            fn += actual and not predicted
    assert (tp, fp, fn) == (18, 0, 3)
    # In column order AD, BC, CD, BD, AC, AB; the diagonal point X is AD intersect BC.
    target = ['100011','010101','011010','101100','110000']
    for e,f in combinations(range(7),2):
        base = next(l for l in vertices if incidence(vertices[e],l) and incidence(vertices[f],l))
        outside = [p for p in vertices if not incidence(p,base)]
        diagonal = next(p for p in vertices if incidence(p,base) and p not in (vertices[e],vertices[f]))
        successes = 0
        for a,b,c,d in permutations(outside):
            joins = [next(l for l in vertices if incidence(u,l) and incidence(v,l))
                     for u,v in [(a,d),(b,c),(c,d),(b,d),(a,c),(a,b)]]
            matrix = [''.join(str(int(incidence(p,l))) for l in joins) for p in [a,b,c,d,diagonal]]
            successes += matrix==target
        assert successes>0
    print(f'Fano: 49 cells, {tp} true positives, {fp} false positives, {fn} misses, score {tp-fp}.')
    print('All 21 pairs of omitted rows leave the same four-intersection quadrangle as an induced submatrix.')


if __name__=='__main__':
    main()
