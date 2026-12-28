"""Greedy forward and inverse checks. No reliance on the binomial proof."""
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import sys


def binary(x):
    return format(x, "b") if x else ""


def assign(inputs, outputs):
    # All earlier positions of the requested class have been used.
    cursor = [0] * (1 + max(inputs))
    for key in inputs:
        y = cursor[key]
        while outputs[y] != key:
            y += 1
        cursor[key] = y + 1
        yield y


def alternating(count):
    x = 0
    for k in range(count):
        yield x
        x = 4*x + (1 if k % 2 == 0 else 2)


def compare(path, values, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected edition of {path.name}")
    rows = [tuple(map(int, line.split())) for line in data.splitlines()
            if line.strip() and not line.startswith(b"#")]
    assert rows == list(enumerate(values))
    print(f"{path.name} matches {len(rows)} rows.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active.")
    size = 2**19
    runs = [sum(1 for _ in groupby(binary(x))) for x in range(size)]
    ones = [binary(x).count("1") for x in range(size)]
    forward = list(assign(runs, ones))
    inverse = list(assign(ones, runs))
    assert all(inverse[y] == x for x, y in enumerate(forward))
    fixed = [x for x, y in enumerate(forward) if x == y]
    expected = list(alternating(1001))
    assert fixed == [x for x in expected if x < size]

    # Test the stronger intermediate conclusion about unequal indices.
    g, h = [0]*20, [0]*20
    other = 0
    for x, (i, j) in enumerate(zip(runs, ones)):
        if g[i] == h[j] and i != j:
            assert i > j and x.bit_length() == i+j+1
            other += 1
        g[i] += 1
        h[j] += 1
    print(f"{size} inputs. Fixed points {fixed}. Other ties {other}.")

    if len(sys.argv) == 2:
        root = Path(sys.argv[1])
        compare(root / "b341910.txt", forward[:8192],
                "9a1d7d97da7ee70ac5a00b50c10e73c9c5b3aa0c4a3d57a215a17ada33d08463")
        compare(root / "b341911.txt", inverse[:8192],
                "e5e3430565a6da65f98e29273c5d81e49ed1fd1fb66f2b8afb937d86afec54be")
        compare(root / "b037481.txt", expected,
                "17d91542e86a2aff0fb91365337d018ad602d6caca9b4ec93ac8c58309eb6e6e")
    elif len(sys.argv) > 2:
        raise SystemExit("usage: python3 check_matching.py [directory-with-b-files]")


if __name__ == "__main__":
    main()
