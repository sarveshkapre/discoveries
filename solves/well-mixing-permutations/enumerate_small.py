"""Enumerate well-mixing permutation classes directly at orders 2 through 5."""
from itertools import permutations


def latin_squares(n, first=None):
    """Generate reduced first squares, or first-row-normalized orthogonal mates."""
    symbols = tuple(range(n))
    rows = [symbols]
    columns = [{i} for i in symbols]
    used = set(zip(first[0], symbols)) if first else set()
    choices = list(permutations(symbols))

    def extend():
        i = len(rows)
        if i == n:
            yield tuple(rows)
            return
        for row in choices:
            if first is None and row[0] != i:
                continue
            if any(v in col for col, v in zip(columns, row)):
                continue
            pairs = set(zip(first[i], row)) if first else set()
            if pairs & used:
                continue
            rows.append(row)
            used.update(pairs)
            for col, v in zip(columns, row):
                col.add(v)
            yield from extend()
            for col, v in zip(columns, row):
                col.remove(v)
            used.difference_update(pairs)
            rows.pop()

    yield from extend()


def orbit(first, second):
    """All normalized representatives reached by the four symbol maps and two swaps."""
    n = len(first)
    forms = set()
    for a, b in ((first, second), (second, first)):
        for left, right in ((a, b), (tuple(zip(*a)), tuple(zip(*b)))):
            for rows in permutations(range(n)):
                for col0 in range(n):
                    # Normalization forces output labels and the other column positions.
                    label = {left[r][col0]: i for i, r in enumerate(rows)}
                    columns = sorted(range(n), key=lambda c: label[left[rows[0]][c]])
                    other = {right[rows[0]][c]: j for j, c in enumerate(columns)}
                    forms.add((
                        tuple(tuple(label[left[r][c]] for c in columns) for r in rows),
                        tuple(tuple(other[right[r][c]] for c in columns) for r in rows),
                    ))
    return forms


def verify(n):
    pairs = {(a, b) for a in latin_squares(n) for b in latin_squares(n, a)}
    # Exercise the original question's two inverse Latin conditions explicitly.
    for a, b in pairs:
        inv = {(a[i][j], b[i][j]): (i, j) for i in range(n) for j in range(n)}
        assert len(inv) == n*n
        for k in range(2):
            for i in range(n):
                assert len({inv[i, j][k] for j in range(n)}) == n
                assert len({inv[j, i][k] for j in range(n)}) == n
    remaining = pairs.copy()
    sizes = []
    while remaining:
        current = orbit(*min(remaining))
        assert current <= remaining
        sizes.append(len(current))
        remaining -= current
    return len(pairs), sorted(sizes)


if __name__ == "__main__":
    for n in range(2, 6):
        count, sizes = verify(n)
        print(f"n={n}, reduced ordered pairs={count}, classes={len(sizes)}, sizes={sizes}")
