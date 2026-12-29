"""Recover the two affine tables, without using the supplied data.

Run the original chronological rule for parameters 0 and 1 and group
centres into progressions of difference 12. Interpolation suggests the
rows. Only the separate polynomial tests and the Lean proof justify
using them for all parameters.
"""
import json


def rows(r, restart):
    m = 134442 + 279936 * r
    stop = 6 * m + 2 if restart else 16 * m
    taken = bytearray(stop + 1)
    marked = bytearray(stop + 1)
    if restart:
        marked[2 * m + 2] = 1
    taken[:4] = b"\x01" * 4
    a, b, c, y = 0, 1, 2, 3
    latest = {}
    progressions = []
    for x in range(4, stop + 1):
        if marked[x]:
            continue
        mark = -m * a + m * b + (m - 7) * c + (14 - m) * y - 6 * x
        if mark == x or (0 <= mark < x and taken[mark]):
            continue
        # Only marks inside this finite window can affect a later trial.
        if x < mark <= stop:
            marked[mark] = 1
        taken[x] = 1
        key = y % 12, y - c, c - b, b - a, x - y
        last = latest.get(key)
        if last is not None and last[1] + 12 == y:
            last[1] = y
        else:
            row = [y, y, *key[1:]]
            latest[key] = row
            progressions.append(row)
        a, b, c, y = b, c, y, x
    if y != stop:
        raise ValueError("Terminal point was not chosen")
    return progressions


def reconstruct(restart):
    first = rows(0, restart)
    second = rows(1, restart)
    if len(first) != len(second):
        raise ValueError("Row patterns have different lengths")
    return [[z for u, v in zip(a, b) for z in (u, v - u)]
            for a, b in zip(first, second)]


if __name__ == "__main__":
    print(json.dumps([reconstruct(False), reconstruct(True)]))
