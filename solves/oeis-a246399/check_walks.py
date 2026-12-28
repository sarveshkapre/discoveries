"""Exhaust initial pairs, including both zero boundaries, in order of seed sum."""

from pathlib import Path
import sys


def predicted(m):
    f, g = 1, 2
    while m + 3 > 2*g:
        f, g = g, f + g
    left = min(m, g - 1)
    return left*f + (m-left)*g


def first_hits(limit, stop):
    # A new hit at seed sum m can never be improved by a later pair.
    seen = bytearray(limit + 1)
    seen[0] = 1
    for m in range(1, stop + 1):
        first = limit + 1
        for a in range(m + 1):
            u, v = a, m - a
            while u <= limit:
                if not seen[u]:
                    seen[u] = 1
                    first = min(first, u)
                u, v = v, u + v
        if first > limit:
            raise ValueError(f"no first occurrence below bound for m={m}")
        yield first


def main():
    stop, limit = 1000, 500_000
    table = {}
    if len(sys.argv) > 1:
        for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
            if line and line[0].isdigit():
                m, x = map(int, line.split())
                table[m] = x
    previous = 0
    for m, first in enumerate(first_hits(limit, stop), 1):
        if first != predicted(m) or first <= previous:
            raise ValueError(f"formula or monotonicity failure for m={m}")
        if len(sys.argv) > 1 and first != table[m]:
            raise ValueError(f"table disagrees for m={m}")
        previous = first
    print(f"All {stop} first hits agree, ending at {previous}.")
    if table:
        print(f"Matched all {stop} published terms.")


if __name__ == "__main__":
    main()
