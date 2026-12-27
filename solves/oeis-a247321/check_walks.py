"""Enumerate signed step strings independently of the Lean height encoding."""
from itertools import product


def counts(start, length):
    row = [0] * 4
    for steps in product((-1, 1, 2), repeat=length):
        y = start
        for step in steps:
            y += step
            if not 0 <= y <= 3:
                break
        else:
            row[y] += 1
    return row + [sum(row)]


def numerator(xs):
    return [sum(c * xs[n - i] for i, c in enumerate([1, 0, -3, -2, 1]) if i <= n)
            for n in range(len(xs))]


expected = [
    [[1, 0, -2, -1], [0, 1, 1, -1], [0, 1, 1, 1], [0, 0, 2, 2], [1, 2, 2, 1]],
    [[0, 1, 0, -1], [1, 0, -1, 0], [0, 1, 2, 0], [0, 1, 1, 1], [1, 3, 2, 0]],
]

if __name__ == "__main__":
    for start in range(4):
        table = [counts(start, n) for n in range(12)]
        for end, xs in enumerate(zip(*table)):
            coeffs = numerator(xs)
            assert not any(coeffs[4:]), (start, end, coeffs)
            if start < 2:
                assert coeffs[:4] == expected[start][end], (start, end, coeffs)
    print("All four starts, all endpoints and totals agree for lengths 0 through 11.")
