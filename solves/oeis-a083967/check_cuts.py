"""Enumerate words and try every proper cut. Optionally check the OEIS table."""

from itertools import product
from pathlib import Path
import sys


def valid_cuts(word):
    return [i for i in range(1, len(word)) if sum(word[:i]) == sum(word[i:])]


def check_base(base, width):
    count = 0
    for first in range(1, base):
        for tail in product(range(base), repeat=width - 1):
            count += bool(valid_cuts((first,) + tail))
    assert count == (base - 1) * base ** (width - 2)
    return count


def check_table(path):
    terms = []
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            index, value = map(int, line.split())
            assert index == len(terms) + 1
            terms.append(value)
    assert len(terms) == 1001
    assert terms == [k for k in range(1, terms[-1] + 1)
                     if valid_cuts(tuple(map(int, str(k))))]
    print("Matched 1001 terms.")


if __name__ == "__main__":
    assert valid_cuts((1, 0, 0, 1)) == [1, 2, 3]
    assert not valid_cuts((1, 2, 1))  # Equal sums after rearranging do not qualify.
    for b in range(2, 11):
        print(b, [check_base(b, w) for w in range(2, 7)])
    if len(sys.argv) == 2:
        check_table(sys.argv[1])
