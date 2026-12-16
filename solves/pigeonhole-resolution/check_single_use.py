"""Independently check the finite ingredients of the single-use obstruction."""

from itertools import permutations

PIGEONS = range(5)
HOLES = range(1, 5)
ROWS = [frozenset(4 * p + h for h in HOLES) for p in PIGEONS]
COLLISIONS = {
    frozenset({-(4 * u + h), -(4 * v + h)})
    for u, v in permutations(PIGEONS, 2) for h in HOLES
}


def satisfies(clause, true):
    return any((abs(lit) in true) == (lit > 0) for lit in clause)


DIRECT = {
    (row - {-lit}) | (collision - {lit})
    for row in ROWS for collision in COLLISIONS
    for lit in collision if -lit in row
}


def main():
    basis = set(ROWS) | DIRECT
    all_true = frozenset(range(1, 21))
    assert len(DIRECT) == 80
    assert all(satisfies(clause, all_true) for clause in basis)
    checked = 0
    for u, v in permutations(PIGEONS, 2):
        for h in HOLES:
            pivot, marker = 4 * v + h, 4 * u + h
            collision = frozenset({-pivot, -marker})
            others = [p for p in PIGEONS if p not in (u, v)]
            critical = [
                {pivot, marker} | {4 * p + c for p, c in zip(others, placement)}
                for placement in permutations([c for c in HOLES if c != h])
            ]
            for true in critical:
                assert [c for c in (set(ROWS) | COLLISIONS) if not satisfies(c, true)] == [collision]
            possible = sorted(all_true - set.union(*critical))
            assert len(possible) == 9
            assert set.intersection(*critical) == {pivot, marker}
            countermodels = {}
            for g in HOLES:
                if g == h:
                    continue
                omitted = 4 * v + g
                true = {omitted, marker} | {4 * p + c for p in others for c in HOLES
                                            if c not in (g, h)}
                assert all(satisfies(clause, true) for clause in basis)
                countermodels[omitted] = true
            for mask in range(1 << len(possible)):
                positives = {lit for i, lit in enumerate(possible) if mask >> i & 1}
                for extra in (set(), {-marker}):
                    parent = positives | extra | {pivot}
                    child = (parent - {pivot}) | {-marker}
                    assert all(not satisfies(child, true) for true in critical)
                    if ROWS[v] <= parent:
                        assert (ROWS[v] - {pivot}) | {-marker} in DIRECT
                    else:
                        omitted = next(iter(ROWS[v] - parent))
                        assert not satisfies(parent, countermodels[omitted])
                    checked += 1
    assert checked == 81920
    print(f"Checked {checked:,} parent shapes across 80 collision orientations.")


if __name__ == "__main__":
    main()
