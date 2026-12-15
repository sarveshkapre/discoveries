"""Try every single-coordinate shortening of a supplied 59-point packing.

Keep the blocks avoiding the removed coordinate, list every possible new
six-block, and check whether a 100-block completion exists.
"""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def possible_blocks(points, retained):
    neighbors = [points & ~(1 << x) for x in range(points.bit_length())]
    for block in retained:
        for x in positions(block):
            neighbors[x] &= ~block

    def extend(prefix, pool, need):
        if need == 0:
            yield prefix
            return
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            yield from extend(prefix | bit, pool & neighbors[bit.bit_length() - 1], need - 1)

    return list(extend(0, points, 6))


def completions(candidates, need):
    # A compatible family is a clique. Greedy coloring of the remaining graph
    # gives a rigorous upper bound on the number of additional members.
    adjacent = [0] * len(candidates)
    for i, j in combinations(range(len(candidates)), 2):
        if (candidates[i] & candidates[j]).bit_count() <= 1:
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i

    def visit(available, missing, chosen):
        if not missing:
            yield tuple(candidates[i] for i in chosen)
            return
        colored = available
        order = []
        bounds = []
        color = 0
        while colored:
            color += 1
            independent = colored
            while independent:
                bit = independent & -independent
                i = bit.bit_length() - 1
                colored ^= bit
                independent &= ~bit & ~adjacent[i]
                order.append(i)
                bounds.append(color)
        for i, bound in zip(reversed(order), reversed(bounds)):
            if bound < missing:
                return
            yield from visit(available & adjacent[i], missing - 1, chosen + [i])
            available ^= 1 << i

    yield from visit((1 << len(candidates)) - 1, need, [])


def validate(words, points):
    return (all(w.bit_count() == 6 and w & ~points == 0 for w in words)
            and all((w & v).bit_count() <= 1 for w, v in combinations(words, 2)))


def trial(words, n, coordinate):
    points = ((1 << n) - 1) ^ (1 << coordinate)
    retained = [w for w in words if not w >> coordinate & 1]
    candidates = possible_blocks(points, retained)
    added = next(completions(candidates, 100 - len(retained)), ())
    completed = retained + list(added)
    if not validate(completed, points):
        raise AssertionError('invalid completion')
    return completed, (len(retained), len(candidates), len(added))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('--output', type=Path, help='write a 100-block length-58 witness if found')
    args = parser.parse_args()
    base, *rows = args.seed.read_text().split()
    words = [int(row, 16) for row in rows]
    n = 59
    if base != '$BASE=16' or len(words) != 100 or not validate(words, (1 << n) - 1):
        raise ValueError('expected a 100-block packing on 59 points')
    results = Counter()
    for coordinate in range(n):
        packing, stats = trial(words, n, coordinate)
        results[stats] += 1
        if len(packing) >= 100 and args.output:
            below = (1 << coordinate) - 1
            compact = [(w & below) | (w >> 1 & ~below) for w in packing]
            assert validate(compact, (1 << (n - 1)) - 1)
            args.output.write_text('$BASE=16\n' + ''.join(f'{w:X}\n' for w in compact))
    for (kept, candidates, added), frequency in sorted(results.items()):
        print(f'{frequency} coordinates: kept {kept}, candidates {candidates}, '
              f'100-block completion {kept + added >= 100}')
