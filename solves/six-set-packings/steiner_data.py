"""Read only the numeric block lists from Krčadinac's published design data."""
import argparse
import gzip
from itertools import combinations
from pathlib import Path
import re


def read_designs(path):
    with gzip.open(path, 'rt', encoding='ascii') as source:
        contents = source.read(32_000_001)
    if len(contents) > 32_000_000:
        raise ValueError('unexpected archive size')
    for record in contents.split('blocks :=')[1:]:
        blocks = re.match(r'\s*\[\s*((?:\[\s*[0-9,\s]+\]\s*,?\s*)+)\]', record)
        if blocks is None:
            raise ValueError('missing numeric block list')
        rows = []
        pairs = set()
        for raw in re.findall(r'\[([^\]]+)\]', blocks[1]):
            row = tuple(sorted(int(x) - 1 for x in raw.split(',')))
            if len(row) != 5 or len(set(row)) != 5 or not 0 <= row[0] <= row[-1] < 45:
                raise ValueError('invalid point set')
            for pair in combinations(row, 2):
                if pair in pairs:
                    raise ValueError('repeated pair')
                pairs.add(pair)
            rows.append(sum(1 << x for x in row))
        if len(rows) != 99 or len(pairs) != 990:
            raise ValueError('not S(2,5,45)')
        yield rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    with args.output.open('w') as out:
        count = 0
        for design in read_designs(args.archive):
            print(' '.join(f'{w:x}' for w in design), file=out)
            count += 1
    print(f'{count} validated Steiner designs')
