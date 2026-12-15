"""Reconstruct the rational list, finite test and orbit table using integers.

Run with plain Python 3. Option --csv prints only the orbit table.
Option --cells checks the independent C++ output on standard input.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import re
import sys


D = 819200
ALLOWED = sum(((1 << 81920) - 1) << (8192 * (11 * j + 1)) for j in range(9))
WORD = "0676363493236365"


def bits(mask):
    return {i for i, bit in enumerate(bin(mask)[2:][::-1]) if bit == "1"}


@lru_cache(maxsize=None)
def stripes(m, width, exponent):
    stride = 2 * m * width
    pattern = ((1 << (stride * (1 << exponent))) - 1) // ((1 << stride) - 1)
    return ((1 << width) - 1) * pattern


def pull(m, target):
    """Cell v has some child in target, at one of m*v mod D plus 0,...,m-1."""
    width = D // m
    depth = (width - 1).bit_length()
    x = 0
    for i in range(m):
        x |= target >> i
    for j in range(depth):
        step = 1 << j
        mask = stripes(m, step, depth - 1 - j)
        x = (x & mask) | ((x >> ((m - 1) * step)) & (mask << step))
    x &= (1 << width) - 1
    return sum(x << (width * i) for i in range(m))


def push(m, source):
    """The union of all possible children of the cells in source."""
    width = D // m
    depth = (width - 1).bit_length()
    x = 0
    for i in range(m):
        x |= source >> (i * width)
    x &= (1 << width) - 1
    for j in reversed(range(depth)):
        step = 1 << j
        mask = stripes(m, step, depth - 1 - j)
        x = (x & mask) | ((x << ((m - 1) * step)) & (mask << (m * step)))
    return sum(x << i for i in range(m))


def reconstruct():
    live = ALLOWED
    for _ in range(33):
        for m in (2, 5):
            live &= pull(m, live) & push(m, live)
    cells = bits(live)
    assert len(cells) == 1048
    nxt = {}
    for v in cells:
        s = 2 * v % D
        nxt[v], = {s, s + 1} & cells
    assert set(nxt.values()) == cells
    points = set()
    for v in cells:
        x, a, base = v, 0, 1
        while True:
            a = 2 * a + 2 * x // D
            base *= 2
            x = nxt[x]
            if x == v:
                break
        y = Fraction(a, base - 1)
        assert y * D // 1 == v
        points.add(y)
    assert len(points) == len(cells)
    assert all((100 * x // 1) % 11 for x in points)
    assert all({m * x % 1 for x in points} == points for m in (2, 5))

    # Check the exact constants used by the Lean development.
    kernel = Path(__file__).with_name("GridKernel.lean").read_text(encoding="utf-8")
    rows = [(int(q), int(b, 16)) for q, b in re.findall(r"\((\d+), (0x[0-9a-f]+)\)", kernel)]
    assert len(rows) == len({q for q, _ in rows}) == 23
    actual = {(x.numerator, x.denominator) for x in points}
    assert {(a, q) for q, bs in rows for a in bits(bs)} == actual
    return points


def period(x, m):
    y, k = m * x % 1, 1
    while y != x:
        k += 1
        y = m * y % 1
    return k


def orbits(points):
    todo = points.copy()
    table = []
    while todo:
        x = min(todo)
        u, v = period(x, 10), period(x, 2)
        orbit = {x * 2**i * 10**j % 1 for i in range(v) for j in range(u)}
        assert x == min(orbit) and orbit <= todo
        todo -= orbit
        word = str(int(x * (10**u - 1))).zfill(u)
        assert Fraction(int(word), 10**u - 1) == x
        table.append((u, x, v, len(orbit), word))
    assert len(table) == 28
    return sorted(table)


def finite_test(points):
    layers = [ALLOWED] * 38
    progress = []
    for _ in range(7):
        for t in reversed(range(37)):
            layers[t] &= pull(2, layers[t + 1]) & push(5, layers[t + 1])
        for t in range(1, 38):
            layers[t] &= pull(5, layers[t - 1]) & push(2, layers[t - 1])
        progress.append(bin(layers[15]).count("1"))
    q = 10**len(WORD) - 1
    a = int(WORD)
    extra = {Fraction(10**j * 2**15 * a % q, q) for j in range(16)}
    assert len(extra) == 16 and extra.isdisjoint(points)
    cells = bits(layers[15])
    assert cells == {x * D // 1 for x in points | extra}
    assert len({x // 10 for x in cells}) == len(cells) == 1064
    for t in range(38):
        y = str(2**t * a % q).zfill(len(WORD))
        bad = [i for i in range(len(y)) if y[i] == y[(i + 1) % len(y)]]
        assert bool(bad) == (t == 37)
        if t >= 36:
            print("step", t, y, "equal pair starts (zero-based)", bad)
    print("cells at t=15 after each sweep", progress)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertion checks must be enabled")
    pts = reconstruct()
    data = orbits(pts)
    if sys.argv[1:] == ["--csv"]:
        print("period,numerator,denominator,doubling_period,orbit_size,leading_zeroes_retained")
        for u, x, v, n, word in data:
            print(u, x.numerator, x.denominator, v, n, word, sep=",")
    else:
        print(len(pts), "survivors,", len(data), "joint orbits")
        print("decimal periods", sorted(Counter(period(x, 10) for x in pts).items()))
        finite_test(pts)
        if sys.argv[1:] == ["--cells"]:
            n = 100 << 37
            assert list(map(int, sys.stdin)) == sorted(x * n // 1 for x in pts)
            print("Independent final grid matches all 1048 rational addresses.")
        elif len(sys.argv) > 1:
            raise SystemExit("Expected --csv, --cells or no arguments")
