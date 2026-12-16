"""Construct the short block orbits for a cyclic automorphism of order six.

Points 0..35 form six six-cycles. Two consecutive cycles give the two members
of each of six groups. Points 36..53 form three more six-cycles, and 54..56 a
three-cycle. Their phase modulo three determines their seven-point group.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random


def shift(x, k):
    if x < 54:
        return x // 6 * 6 + (x + k) % 6
    return 54 + (x + k) % 3


def group(x):
    return x // 12 * 6 + x % 6 if x < 36 else 18 + x % 3


def orbit(block):
    return tuple(sorted({tuple(sorted(shift(x, k) for x in block)) for k in range(6)}))


def pairs(blocks):
    return {p for block in blocks for p in combinations(block, 2)}


def short_orbits():
    antipodal = [tuple([6 * layer + i, 6 * layer + i + 3])
                 for layer in range(6) for i in range(3)]
    triples = [(6 * layer + i, 6 * layer + i + 2, 6 * layer + i + 4)
               for layer in range(9) for i in range(2)]
    singleton = [tuple(range(i, i+6)) for i in range(0, 36, 6)]
    length2 = [a+b for a,b in combinations(triples, 2)]
    length3 = [a+b+c for a,b,c in combinations(antipodal, 3)]
    mixed3 = [a+b+c for a,b in combinations(antipodal, 2)
              for c in combinations(range(54, 57), 2)]
    options = []
    for length, blocks in [(1, singleton), (2, length2), (3, length3), (3, mixed3)]:
        entries = {}
        for block in blocks:
            if len(set(map(group, block))) != 6:
                continue
            item = orbit(block)
            used = pairs(item)
            if len(item) == length and len(used) == 15*length:
                entries[item] = used
        options.append(list(entries.items()))
    return options


def skeletons(count, seed):
    rng = Random(seed)
    singleton, double, triple, mixed = short_orbits()
    seen = set()
    while len(seen) < count:
        sizes = rng.choice(([1,1,1,1], [1]))
        lists = [singleton for _ in sizes] + [mixed] + ([triple] if len(sizes)==1 else []) + [double,double]
        used = set()
        blocks = []
        for options in lists:
            valid = [item for item in options if used.isdisjoint(item[1])]
            if not valid:
                break
            fam, additions = rng.choice(valid)
            used.update(additions)
            blocks.extend(fam)
        else:
            rows = tuple(sorted(sum(1 << x for x in b) for b in blocks))
            if len(rows) != 11 or len(used) != 165:
                raise ValueError('invalid short system')
            if rows not in seen:
                seen.add(rows)
                yield rows


if __name__ == '__main__':
    args = ArgumentParser(description=__doc__)
    args.add_argument('output', type=Path)
    args.add_argument('--count', type=int, default=32)
    args.add_argument('--seed', type=int, default=57101)
    cfg = args.parse_args()
    with cfg.output.open('w') as dest:
        for rows in skeletons(cfg.count, cfg.seed):
            print(' '.join(f'{row:x}' for row in rows), file=dest)
