"""Check the claimed recurrences using actual triples, without orbit reduction."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys


def coefficients(k):
    if k % 2:
        return [k - 2, 2, k - 2, 1]
    return [
        k - 3, 2, k - 3, k**3 - 6*k**2 + 15*k - 13, 3*k**2 - 11*k + 13,
        k**3 - 7*k**2 + 19*k - 19, k**2 - 4*k + 6, 1, k - 2, 1,
    ]


def count(k, length):
    letters = range(k + 1)
    states = Counter(t for t in product(letters, repeat=3)
                     if all(i + j != k for i, j in combinations(t, 2)))
    terms = [sum(states.values())]
    for _ in range(length):
        new = Counter()
        for (x, y, z), ways in states.items():
            for w in letters:
                if k - w not in (x, y, z):
                    new[y, z, w] += ways
        states = new
        terms.append(sum(states.values()))
    return terms


def read(path):
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    return dict(tuple(map(int, s.split())) for s in lines if s and s[0].isdigit())


def check(terms, coeffs, k):
    d = len(coeffs)
    for n in range(d, len(terms)):
        predicted = sum(c * terms[n-j] for j, c in enumerate(coeffs, 1))
        if terms[n] != predicted:
            raise ValueError(f"recurrence disagrees at n={n}, k={k}")


def main():
    table = read(sys.argv[1]) if len(sys.argv) > 1 else {}
    short = {1: [1], 2: [1, 0, 0, 1], 3: [2, 0, 1],
             4: [2, 0, 1, 14, 3, 6, 0, 1, 1]}
    matched = 0
    for k in range(1, 15):
        terms = count(k, 210 if k == 2 else 36)
        check(terms, coefficients(k), k)
        if k in short:
            check(terms[1:], short[k], k)
        if k == 2 and len(sys.argv) > 2:
            special = read(sys.argv[2])
            if any(special[n] != terms[n] for n in range(1, 211)):
                raise ValueError("A246473 table disagrees")
            print("A246473 matched all 210 supplied terms.")
        if table:
            for n, value in enumerate(terms[1:37], 1):
                index = (n+k-2)*(n+k-1)//2 + n
                if table[index] != value:
                    raise ValueError(f"table disagrees at n={n}, k={k}")
                matched += 1
    print("Both parity laws checked through n=36 for k=1,...,14.")
    if table:
        print(f"A246479 matched {matched} entries.")


if __name__ == "__main__":
    main()
