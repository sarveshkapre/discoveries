"""Lift decimal endings one digit at a time, without CRT or reflection."""

from pathlib import Path
import sys


def counts(limit):
    roots = [0]
    place = 1
    for width in range(1, limit + 1):
        modulus = 10 * place
        roots = [x for d in range(10) for r in roots
                 if pow(x := d * place + r, 3, modulus) == x]
        count = sum(x >= place for x in roots)
        if width >= 3:
            assert len(roots) == 15
            assert 10 <= count <= 13
        yield width, count
        place = modulus


def main():
    values = dict(counts(1000))
    assert values[3] == 13 and values[13] == 10
    print("First width for each count from width 3")
    for c in range(10, 14):
        print(c, min(w for w, n in values.items() if w >= 3 and n == c))
    if len(sys.argv) == 2:
        rows = Path(sys.argv[1]).read_text().splitlines()
        pairs = [tuple(map(int, line.split())) for line in rows
                 if line.strip() and not line.startswith("#")]
        assert pairs == list(values.items())
        print("Matched 1,000 published counts.")


if __name__ == "__main__":
    main()
