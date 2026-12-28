"""Independent integer counts, reduced generating function and OEIS fixtures."""

import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path

ROW_SHA = "6c401ad724abb0d9d8bec906cba6881c09451d3876a6b1a8864991fbd37a801a"
ARRAY_SHA = "38a087bf53f961fb4dbbdfb4224553076b87d2b97d6151fc05f51c770b63c2d8"
STEPS = (1, 1, 2, 2, 3, 3, 4)


def literal(n):
    """Read the definition directly, including length-three blocks."""
    def avoids(w):
        return all(
            sum(w[i:i+k]) != sum(w[i+k:i+2*k])
            for k in range(1, 4) for i in range(7 - 2*k)
        )

    return sum(avoids(w) for w in product(range(n+1), repeat=6))


def endpoint_count(n):
    """Fix b, c, d, e in the word a b c d e f and count admissible pairs a, f."""
    alphabet = set(range(n+1))
    total = 0
    for b, c, d, e in product(range(n+1), repeat=4):
        if b == c or c == d or d == e or b+c == d+e:
            continue
        left = {b, c+d-b} & alphabet
        right = {e, c+d-e} & alphabet
        pairs = (n+1-len(left)) * (n+1-len(right))
        # Equal triples require f = a + h. Count this forbidden diagonal once.
        h = b+c-d-e
        lo, hi = max(0, -h), min(n, n-h)
        forbidden = left | {f-h for f in right}
        equal = max(0, hi-lo+1) - sum(lo <= a <= hi for a in forbidden)
        total += pairs - equal
    return total


def product_of_differences():
    coeffs = [1]
    for d in STEPS:
        coeffs = [x-y for x, y in zip(coeffs + [0]*d, [0]*d + coeffs)]
    return coeffs


def remainder(p, q):
    """Remainder modulo a monic polynomial, low powers first."""
    p = list(p)
    assert q[-1] == 1
    while len(p) >= len(q):
        shift, lead = len(p) - len(q), p[-1]
        for j, c in enumerate(q):
            p[shift+j] -= lead*c
        p.pop()
    return p


def check_numerator(a, den):
    p = [sum(den[j]*a[k-j] for j in range(k+1)) for k in range(17)]
    assert p == [0, 0, 30, 380, 1988, 5580, 11394, 17084, 20602, 19128,
                 14516, 8152, 3586, 972, 268, 0, 0]
    assert remainder(p, [-1, 1]) == [103680]
    assert remainder(p, [1, 1]) == [1088]
    assert remainder(p, [1, 1, 1]) == [-144, -72]
    assert remainder(p, [1, 0, 1]) == [-32, 64]


def fixture(directory, name, expected):
    data = (directory / name).read_bytes()
    assert sha256(data).hexdigest() == expected, name
    return dict(tuple(map(int, line.split())) for line in data.splitlines())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing both original OEIS b-files")
    directory = parser.parse_args().directory
    a = [endpoint_count(n) for n in range(17)]
    assert a[:6] == [literal(n) for n in range(6)]
    den = product_of_differences()
    assert den == [1, -2, -1, 2, 2, 2, -5, -2, 0, 2, 5, -2, -2, -2, 1, 2, -1]
    check_numerator(a, den)
    for _ in range(17, 136):
        a.append(-sum(c*a[-i] for i, c in enumerate(den[1:], start=1)))
    terms = dict(enumerate(a[1:], start=1))
    encoded = "".join(f"{i} {v}\n" for i, v in terms.items()).encode()
    assert sha256(encoded).hexdigest() == ROW_SHA
    print("Direct counts through 16, reduced numerator and A215193 digest through 135 verified.")
    if directory is not None:
        assert fixture(directory, "b215193.txt", ROW_SHA) == terms
        array = fixture(directory, "b215190.txt", ARRAY_SHA)
        row = {n: array[(n+4)*(n+5)//2 + 6] for n in range(1, 13)}
        assert row == {n: terms[n] for n in row}
        print("Both files verified. Row six of A215190 agrees at all 12 available indices.")


if __name__ == "__main__":
    main()
