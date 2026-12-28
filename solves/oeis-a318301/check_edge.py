"""Compare Nagel's original sums with unsigned matrix counts, optionally with OEIS."""

import sys
from math import comb
from pathlib import Path


def edges(limit):
    row = [1]
    yield row[0]
    for n in range(1, limit + 1):
        current = []
        for k in range(n + 1):
            current.append(sum(current) + sum(row[k:]))
        yield current[0]
        row = current


def matrix_counts(limit):
    # State r records the number of rows hit so far. Every previously
    # available row remains available in the next column.
    counts = [1]
    yield counts[0]
    for n in range(1, limit + 1):
        new = [0] * (n + 1)
        for r, ways in enumerate(counts):
            for added in range(n - r + 1):
                # Choose fresh rows and an arbitrary subset of old ones.
                # Exclude the empty column when there are no fresh rows.
                choices = comb(n - r, added) * (2**r - (added == 0))
                new[r + added] += ways * choices
        counts = new
        yield counts[n]


def main():
    limit = 80
    edge = list(edges(limit))
    for n, actual in enumerate(matrix_counts(limit)):
        if edge[n] != actual:
            raise ValueError(f"triangle disagrees at n = {n}")
    print(f"Unsigned enumeration agrees with every left edge through n = {limit}.")
    if len(sys.argv) > 1:
        data = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
        table = dict(tuple(map(int, line.split())) for line in data if line and line[0].isdigit())
        for n, value in enumerate(edge):
            if table[n] != value:
                raise ValueError(f"table disagrees at n = {n}")
        print(f"All {limit + 1} values agree with the supplied table.")


if __name__ == "__main__":
    main()
