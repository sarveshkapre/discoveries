"""Exact chromatic symmetric coefficients of ordinary rectangular ladders."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial


@lru_cache(maxsize=None)
def frontier_moves(top, bottom):
    """A zero bottom means its frontier vertex shares the top component."""
    moves = Counter()
    for selected in range(8):
        parent = [0, 1 if bottom else 0, 2, 3]
        size = [top, bottom, 1, 1]

        def root(vertex):
            while parent[vertex] != vertex:
                vertex = parent[vertex]
            return vertex

        for bit, (u, v) in enumerate(((0, 2), (1, 3), (2, 3))):
            if (selected >> bit) & 1:
                a, b = root(u), root(v)
                if a != b:
                    parent[b] = a
                    size[a] += size[b]
        a, b = root(2), root(3)
        closed = tuple(size[i] for i in range(4) if parent[i] == i and i not in (a, b))
        moves[size[a], size[b] if a != b else 0, closed] += (-1) ** selected.bit_count()
    return tuple((state, weight) for state, weight in moves.items() if weight)


def power_rows(last):
    states = {(1, 1, ()): 1, (2, 0, ()): -1}
    for n in range(1, last + 1):
        row = Counter()
        for (a, b, closed), weight in states.items():
            active = (a, b) if b else (a,)
            row[tuple(sorted((*closed, *active)))] += weight
        yield n, {parts: weight for parts, weight in row.items() if weight}
        if n == last:
            break
        following = defaultdict(int)
        for (a, b, closed), weight in states.items():
            for (c, d, new_closed), sign in frontier_moves(a, b):
                following[c, d, tuple(sorted((*closed, *new_closed)))] += weight * sign
        states = {state: weight for state, weight in following.items() if weight}


@lru_cache(maxsize=None)
def partitions(total, start=1):
    if total == 0:
        return ((),)
    return tuple((first, *tail) for first in range(start, total + 1)
                 for tail in partitions(total - first, first))


@lru_cache(maxsize=None)
def power_part(total):
    result = {}
    for parts in partitions(total):
        numerator = (-1) ** (total - len(parts)) * total * factorial(len(parts) - 1)
        denominator = 1
        for count in Counter(parts).values():
            denominator *= factorial(count)
        assert numerator % denominator == 0
        result[parts] = numerator // denominator
    return result


@lru_cache(maxsize=2048)
def expand_power(parts):
    if len(parts) == 1:
        return power_part(parts[0])
    output = defaultdict(int)
    for left, a in expand_power(parts[:-1]).items():
        for right, b in power_part(parts[-1]).items():
            output[tuple(sorted((*left, *right)))] += a * b
    return output


def elementary_row(powers):
    row = defaultdict(int)
    for parts, a in powers.items():
        for key, b in expand_power(parts).items():
            row[key] += a * b
    return dict(row)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("last", type=int)
    args = parser.parse_args()
    for n, powers in power_rows(args.last):
        row = elementary_row(powers)
        negative = sorted((value, parts) for parts, value in row.items() if value < 0)
        print(n, len(powers), sum(v!=0 for v in row.values()), sum(row.values()), negative[:8], flush=True)
        if negative:
            break


if __name__ == "__main__":
    main()
