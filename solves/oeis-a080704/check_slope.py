"""Check direct membership against independent gap substitution and the cubic."""

from itertools import chain
from pathlib import Path
from sys import argv


def direct(limit):
    terms = [0, 2]
    values = {2}
    for n in range(2, limit + 1):
        value = terms[-1]
        if n in values:
            value += 1
            while value % 2:
                value += 1
        else:
            value += 3
        terms.append(value)
        values.add(value)
    return terms


def gaps():
    images = {1: [2], 2: [3, 1], 3: [3, 3, 2]}
    word = [2]  # First listed gap, a(2)-a(1).
    while True:
        yield from word
        word = list(chain.from_iterable(images[k] for k in word))


def check(limit):
    a = direct(limit)
    for n, d in zip(range(2, limit + 1), gaps()):
        if a[n] - a[n - 1] != d:
            raise ValueError(f"Gap mismatch at {n}")
    count = 0
    for n in range(1, limit + 1):
        if a[n] > limit or a[a[n]] > limit:
            break
        if a[a[a[n]]] + 2*n + 2 != 2*a[a[n]] + 2*a[n]:
            raise ValueError(f"Iterate mismatch at {n}")
        count += 1

    # Evaluate 10^27 times the cubic at consecutive billionths.
    q = 10**9
    left = 2_481_194_304

    def scaled(x):
        return x**3 - 2*x*x*q - 2*x*q*q + 2*q**3

    if not scaled(left) < 0 < scaled(left + 1):
        raise ValueError("Invalid cubic bracket")
    print(f"{limit - 1:,} gaps, {count:,} third iterates and the cubic bracket agree.")
    print(f"a({limit}) / {limit} = {a[limit] / limit:.9f}")
    return a


def compare(path, a):
    rows = [s.split() for s in Path(path).read_text().splitlines()
            if s.strip() and not s.lstrip().startswith("#")]
    if len(rows) != 10_000:
        raise ValueError("Expected indices 1 through 10000")
    for n, (i, value) in enumerate(rows, 1):
        if int(i) != n or a[n] != int(value):
            raise ValueError((n, a[n], i, value))
    print("All 10,000 OEIS entries agree.")


if __name__ == "__main__":
    terms = check(250_000)
    if len(argv) == 2:
        compare(argv[1], terms)
