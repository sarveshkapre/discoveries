"""Cross-check the band convention by the permutation definition of permanent."""
from itertools import permutations
from math import prod


def minimum(n):
    # Each surviving column permutation gives n nonnegative band indices.
    terms = [
        tuple(j + 1 - i for i, j in enumerate(cols))
        for cols in permutations(range(n))
        if all(i <= j + 1 for i, j in enumerate(cols))
    ]
    return min(
        sum(prod(bands[k] for k in term) for term in terms)
        for bands in permutations(range(1, n + 2))
    )


if __name__ == "__main__":
    values = [minimum(n) for n in range(7)]
    if values != [1, 1, 7, 24, 82, 280, 956]:
        raise ValueError(values)
    print(values)
