"""Generate the products directly, then subtract the largest affordable one."""

from bisect import bisect_right
from collections import Counter
from itertools import count
from math import isqrt
from pathlib import Path
from sys import argv


def coins(limit):
    values = {1}
    primorial = 1
    for p in count(2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        primorial *= p
        if primorial > limit:
            break
        additions = {x * primorial for x in values if x * primorial <= limit}
        values.update(additions)
    return sorted(values)


def expansion(n, values):
    while n:
        picked = values[bisect_right(values, n) - 1]
        yield picked
        n -= picked


def check(limit):
    values = coins(limit)
    examples = {4: [2, 2], 5: [2, 2, 1], 21: [12, 6, 2, 1], 720: [420, 210, 60, 30]}
    for n, terms in examples.items():
        if list(expansion(n, values)) != terms:
            raise ValueError(f"Wrong expansion at {n}")
    data = []
    for n in range(limit + 1):
        freq = Counter(expansion(n, values))
        largest = max(freq.values(), default=0)
        if largest > 2:
            raise ValueError((n, freq))
        data.append(largest)
    print(f"Greedy expansions through {limit:,} checked with {len(values)} coins.")
    return data


def compare(data, path):
    lines = [s.split() for s in Path(path).read_text().splitlines()
             if s.strip() and not s.lstrip().startswith("#")]
    if len(lines) != len(data):
        raise ValueError("Expected the full table through 30030")
    for n, (i, digit) in enumerate(lines):
        if int(i) != n or int(digit) != data[n]:
            raise ValueError((n, i, digit, data[n]))
    print(f"All {len(lines):,} table entries agree.")


if __name__ == "__main__":
    result = check(30030)
    if len(argv) == 2:
        compare(result, argv[1])
