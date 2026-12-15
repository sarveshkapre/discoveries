"""Test all exchanges removing at most six words from a supplied packing."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations


def replacement(words, need):
    if need == 0:
        return ()
    for i, w in enumerate(words):
        others = words[i+1:]
        if len(others) < need-1:
            break
        choice = replacement([v for v in others if (v & w).bit_count() <= 1], need-1)
        if choice is not None:
            return (w, *choice)
    return None


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def audit(path, size, bound):
    groups = defaultdict(list)
    with open(path) as f:
        for line in f:
            w, lo, hi = (int(s,16) for s in line.split())
            cost = lo | hi << 64
            if cost.bit_count() <= bound:
                groups[cost].append(w)
    masks = [1 << j for j in range(size)]
    def compatible_sets(counts, k):
        neutral = improve = 0
        for gone, count in counts.items():
            if k == 0 or count < k:
                continue
            subset = gone
            candidates = list(groups.get(0, ()))
            while subset:
                candidates.extend(groups.get(subset, ()))
                subset = (subset-1) & gone
            if replacement(candidates, k) is not None:
                neutral += 1
                gain = replacement(candidates, k+1)
                if gain is not None:
                    improve += 1
                    if improve == 1:
                        print('remove',list(indices(gone)),'insert',[hex(w) for w in gain])
        return neutral, improve

    for k in range(bound+1):
        neutral = 0
        improve = int(k == 0 and bool(groups.get(0)))
        for first in range(size-k+1) if k else ():
            counts = Counter()
            for cost, words in groups.items():
                # Index every removal set by its least member. This bounds memory.
                if cost & (masks[first]-1):
                    continue
                base = cost | masks[first]
                d = k-base.bit_count()
                if d < 0:
                    continue
                if d == 0:
                    counts[base] += len(words)
                    continue
                choices = (b for b in masks[first+1:] if not base & b)
                for extra in combinations(choices,d):
                    counts[base | sum(extra)] += len(words)
            local_neutral, local_gain = compatible_sets(counts,k)
            neutral += local_neutral
            improve += local_gain
        print(f'removed={k} neutral-or-better sets={neutral} improving sets={improve}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('neighbors')
    parser.add_argument('size',type=int)
    parser.add_argument('bound',type=int,choices=range(7))
    args = parser.parse_args()
    audit(args.neighbors,args.size,args.bound)
