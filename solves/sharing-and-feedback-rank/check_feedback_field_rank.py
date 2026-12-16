"""Audit ordinary field ranks of universal negative matrices of feedback gates."""

from functools import lru_cache
from fractions import Fraction
from itertools import product
from random import Random


@lru_cache(None)
def coordinates(k):
    size = 1 << (2 * k)
    return tuple(sum(1 << word for word in range(size) if word & (1 << bit))
                 for bit in range(2 * k))


def fixed_point(tableau, outputs):
    k = len(tableau)
    raw = coordinates(k)
    wires = [0] * k
    while True:
        next_wires = []
        for gate, arms in enumerate(tableau):
            pair = []
            for side, dependency in enumerate(arms):
                value = raw[2 * gate + side]
                for i in range(k):
                    if dependency & (1 << i):
                        value |= wires[i]
                pair.append(value)
            next_wires.append(pair[0] & pair[1])
        if next_wires == wires:
            break
        wires = next_wires
    accepted = 0
    for i in range(k):
        if outputs & (1 << i):
            accepted |= wires[i]
    return accepted


def cut_supports(tableau, outputs):
    k = len(tableau)
    masks = set()
    for orientation in range(1 << k):
        reached = outputs
        while True:
            previous = reached
            for i, pair in enumerate(tableau):
                if reached & (1 << i):
                    reached |= pair[(orientation >> i) & 1]
            if previous == reached:
                break
        masks.add(reached | ((orientation & reached) << k))
    return [cut & ((1 << k) - 1) for cut in masks]


def extended_masks(tableau, outputs):
    """Read one or both arms on each reached gate, independently of polynomial arithmetic."""
    k = len(tableau)
    masks = {}
    for selection in product((1, 2, 3), repeat=k):
        reached = outputs
        while True:
            previous = reached
            for gate, arms in enumerate(tableau):
                if reached & (1 << gate):
                    for side, sources in enumerate(arms):
                        if selection[gate] & (1 << side):
                            reached |= sources
            if previous == reached:
                break
        word = sum(selection[i] << (2 * i) for i in range(k) if reached & (1 << i))
        sign = (-1) ** (word.bit_count() - reached.bit_count())
        masks[word] = sign
    return masks


@lru_cache(maxsize=1024)
def coefficients(accepted, k):
    size = 1 << (2 * k)
    coeff = [1 - (accepted >> (size - 1 - absent) & 1) for absent in range(size)]
    for bit in range(2 * k):
        width = 1 << bit
        for start in range(0, size, width * 2):
            for i in range(start + width, start + width * 2):
                coeff[i] -= coeff[i - width]
    return tuple(coeff)


@lru_cache(maxsize=1024)
def ranks(accepted, k):
    coeff = coefficients(accepted, k)
    return tuple(sum(bool(x) if p == 0 else bool(x % p) for x in coeff)
                 for p in (0, 2, 3, 5, 7)), max(abs(x) for x in coeff)


def direct_gf2(accepted, k):
    size = 1 << (2 * k)
    basis = {}
    for raw in range(size):
        row = sum((1 - (accepted >> (raw | col) & 1)) << col for col in range(size))
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def audit(tableau, outputs, direct=False, extended=False):
    k = len(tableau)
    size = 1 << k
    accepted = fixed_point(tableau, outputs)
    ranks_by_field, height = ranks(accepted, k)
    assert height == 1
    assert len(set(ranks_by_field)) == 1
    if extended:
        coeff = coefficients(accepted, k)
        assert {i: c for i, c in enumerate(coeff) if c} == extended_masks(tableau, outputs)
    if direct:
        assert direct_gf2(accepted, k) == ranks_by_field[1]
    support = cut_supports(tableau, outputs)
    missing = [size - 1 - s for s in support if s < size - 1]
    width = max((m.bit_count() for m in missing), default=0)
    defect = size - len(support)
    ternary_bound = 3**k - sum(3**m.bit_count() - 1 for m in missing)
    linear_bound = 3**k - 2 * defect
    assert max(ranks_by_field) <= ternary_bound <= linear_bound
    unique_omissions = width <= 1 and len(set(missing)) == len(missing)
    assert all((r == linear_bound) == unique_omissions for r in ranks_by_field)
    if width <= 1:
        weighted_sum = 0
        for omitted in set(missing):
            readers = sum(bool((left | right) & omitted) for left, right in tableau)
            a = k - 1 - readers
            assert missing.count(omitted) == 1 << a
            weighted_sum += 3**a
        assert set(ranks_by_field) == {3**k - 2 * weighted_sum}
        assert height == 1
    return width, ranks_by_field


def mixed(k):
    tableau = [(2, 0), (1, 0)] + [(1, 2)] * (k - 2)
    return tableau, ((1 << k) - 1) ^ 3


def determinant_and_rank(matrix, prime=0):
    """Exact rational or modular elimination, allowing a missing leading pivot."""
    rows = [[entry % prime if prime else Fraction(entry) for entry in row] for row in matrix]
    order = len(matrix)
    rank, determinant = 0, 1
    for col in range(order):
        pivot = next((j for j in range(rank, order) if rows[j][col]), None)
        if pivot is None:
            continue
        if pivot != rank:
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            determinant = -determinant
        diagonal = rows[rank][col]
        determinant *= diagonal
        for j in range(rank + 1, order):
            factor = rows[j][col] * pow(diagonal, -1, prime) % prime if prime else rows[j][col] / diagonal
            rows[j] = [(x - factor*y) % prime if prime else x - factor*y for x, y in zip(rows[j], rows[rank])]
        rank += 1
    if rank != order:
        determinant = 0
    return (determinant % prime if prime else determinant), rank


def restriction_controls():
    masks = [448, 544, 352, 128, 896, 966, 933, 889, 757, 498]
    codes = [1, 2, 4, 8, 16, 25, 26, 38, 42, 45]
    table = fixed_point(*mixed(3))
    matrix = [[1 - (row >> j & 1) for j in range(10)] for row in masks]
    assert matrix == [[1 - (table >> (x | y) & 1) for y in codes] for x in codes]
    assert determinant_and_rank(matrix) == (1, 10)
    print('Ten-by-ten full/ordinary/parallel = 3/4/5 witness: zero determinant +1.')
    for n in (2, 3, 4, 7):
        matrix = [[int(i == n or j == n or i == j) for j in range(n+1)] for i in range(n+1)]
        for i, row in enumerate(matrix):
            for j, entry in enumerate(row):
                gates = [i < n and j < n and ((i ^ j) >> bit) & 1 for bit in range((n-1).bit_length())]
                assert (not any(gates)) == bool(entry)
        assert determinant_and_rank(matrix) == (1-n, n+1)
        for prime in (2, 3, 5, 7):
            assert determinant_and_rank(matrix, prime) == ((1-n) % prime, n+int(bool((1-n)%prime)))
        if n == 4:
            square = [[matrix[i//5][j//5] * matrix[i%5][j%5] for j in range(25)] for i in range(25)]
            assert determinant_and_rank(square)[1] == 25 and determinant_and_rank(square, 3)[1] == 16
    print('Wildcard restriction: rational determinants 1-n and all ranks match in characteristics 2,3,5,7.')
    print('Two independent four-label restrictions: rank 25 over Q and 16 over F3.')


def main():
    restriction_controls()
    for k in range(1, 4):
        choices = [[(l, r) for l in range(1 << k) for r in range(1 << k)
                    if not (l | r) & (1 << i)] for i in range(k)]
        counts = [0] * (k + 1)
        for j, tableau in enumerate(product(*choices)):
            for out in range(1, 1 << k):
                width, _ = audit(tableau, out, j % 173 == 0, extended=j % 11 == 0)
                counts[width] += 1
        print(f'k={k} labelled no-self-read diagrams by largest omitted set: {counts}', flush=True)
    seed = Random(261126)
    for k in (4, 5):
        for j in range(60):
            tableau = [(seed.randrange(1 << k) & ~(1 << i), seed.randrange(1 << k) & ~(1 << i))
                       for i in range(k)]
            audit(tableau, seed.randrange(1, 1 << k), direct=(k == 4 and j < 2), extended=True)
        print(f'k={k} random feedback controls: 60', flush=True)
    for k in range(3, 8):
        width, orders = audit(*mixed(k), direct=k <= 4, extended=True)
        assert width == 1 and set(orders) == {3**k - 4}
        print(f'k={k} mutual-source exact rank over Q,F2,F3,F5,F7: {orders}', flush=True)
    print('No non-unit nonzero coefficients. Ternary masks and their signs match all certified polynomials.')
    print('Every checked field satisfies the general bounds and the sharp equality test.')


if __name__ == '__main__':
    main()
