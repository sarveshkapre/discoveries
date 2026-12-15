"""Search completions of the 58-point seed after opening two coordinate stars."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from shorten import completions, possible_blocks, validate


def exchange_pair(words, points, a, b):
    stars = (1 << a) | (1 << b)
    retained = {w for w in words if not w & stars}
    removed = words - retained
    transposed = {w ^ stars if (w & stars).bit_count() == 1 else w for w in removed}
    candidates = possible_blocks(points, retained)
    found = 0
    novel = None
    for replacement in completions(candidates, len(removed)):
        found += 1
        new = set(replacement)
        if new != removed and new != transposed and novel is None:
            novel = retained | new
    improvement = next(completions(candidates, len(removed) + 1), None)
    if improvement is not None:
        return retained | set(improvement), found, novel
    return None, found, novel


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('--output', type=Path, help='save the first improved packing')
    args = parser.parse_args()
    base, *rows = args.seed.read_text().split()
    words = {int(s, 16) for s in rows}
    points = (1 << 58) - 1
    if base != '$BASE=16' or len(words) != 99 or not validate(words, points):
        raise ValueError('expected a 99-block packing on 58 points')
    counts = Counter()
    for a, b in combinations(range(58), 2):
        improvement, number, alternative = exchange_pair(words, points, a, b)
        counts[number, alternative is not None, improvement is not None] += 1
        if alternative is not None and not validate(alternative, points):
            raise AssertionError('invalid alternative')
        if improvement is not None:
            if not validate(improvement, points):
                raise AssertionError('invalid improvement')
            if args.output and not args.output.exists():
                args.output.write_text('$BASE=16\n' + ''.join(f'{w:X}\n' for w in sorted(improvement)))
    for (number, alternative, gain), count in sorted(counts.items()):
        print(f'{count} coordinate pairs: {number} completions of size 99, '
              f'beyond transposition {alternative}, improvement {gain}')
