"""Check the regenerated output against the public masks and closed support counts."""
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import sys

def require(condition, key):
    if not condition:
        raise ValueError(key)

def count_at_most(values):
    return comb(comb(values, 2) + 2, 3)

def span(s):
    return count_at_most(s+1) - 2*count_at_most(s) + count_at_most(s-1)

def main():
    data, first, second, reference = map(Path, sys.argv[1:])
    saved = reference.read_text()
    expected = dict(re.findall(r'^(H[234][.]terms) ([a-f0-9]{64})$', saved, re.M))
    require(len(expected) == 3, 'saved polynomial list')
    for name, digest in sorted(expected.items()):
        require(sha256((data/name).read_bytes()).hexdigest() == digest, name)
        print(name, digest)
    masks = {}
    for p, count, bits in re.findall(r'^(\d+) (\d+) (0x[0-9a-f]+)$', saved, re.M):
        p, count, bits = int(p), int(count), int(bits, 16)
        require(p not in masks and bits.bit_length() <= p and bits.bit_count() == count, p)
        masks[p] = bits
    require(len(masks) == 44, 'number of masks')
    for label, table, size, low, high in [('first',first,24,191,317),('second',second,20,331,443)]:
        keys = set()
        for row in table.read_text().splitlines():
            m = re.fullmatch(r'(\d+) \[([0-9, ]*)\]', row)
            if not m:
                require(row == '60794972 signed reduced ratios; 15 exceptional ratios', label)
                continue
            p = int(m[1])
            require(low <= p <= high and p not in keys, p)
            values = [int(x) for x in re.findall(r'\d+', m[2])]
            require(values == [j for j in range(p) if (masks[p] >> j) & 1], p)
            keys.add(p)
        require(len(keys)==size, label)
        print(label, len(keys), 'exact residue tables match')
    counts = (sum(map(span,range(1,65))),span(65),
              30 * sum(comb(s-1,3) for s in range(66,97)))
    require(counts==(134359744,10825361,79347600), counts)
    print('Closed counts through 64, at 65, and on five endpoints at 66 to 96:', *counts)

if __name__ == '__main__':
    main()
