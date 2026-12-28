"""Exact independent checks of the witness and the pencil determinant."""

from itertools import permutations


def form(c):
    return ((0, 0, 3), (0, 2, c), (3, c, -4))


def det(m):
    total = 0
    for p in permutations(range(3)):
        inversions = sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        total += (-1) ** inversions * m[0][p[0]] * m[1][p[1]] * m[2][p[2]]
    return total


def check_eigenpairs(c):
    a = form(c)
    assert det(a) == -18
    for root, v in [(-6, (-4, -c, 8)), (1, (3, -c, 1)), (3, (1, c, 1))]:
        assert all(sum(x * y for x, y in zip(row, v)) == root * v[i]
                   for i, row in enumerate(a))


if __name__ == "__main__":
    check_eigenpairs(-2)
    check_eigenpairs(2)
    a, b = form(-2), form(2)
    # Degree at most three in t, so four exact evaluations suffice.
    for t in range(4):
        pencil = [[y - t * x for x, y in zip(u, v)] for u, v in zip(a, b)]
        assert det(pencil) == -18 * (1 - t) ** 3
    print("Both eigenbases and the cubic pencil determinant agree.")
