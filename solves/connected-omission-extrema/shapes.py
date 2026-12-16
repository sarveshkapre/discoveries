"""Enumerate the unlabeled loopless functional digraphs of a fixed order.

Each weak component is a directed cycle, with an unordered rooted tree at
each cycle vertex. Its code fixes the least rotation of these tree codes.
"""
import argparse
from functools import lru_cache


def forests(total, choices, first=0):
    if total == 0:
        yield ()
        return
    for index in range(first, len(choices)):
        size, code = choices[index]
        if size > total:
            break
        for tail in forests(total - size, choices, index):
            yield (code, *tail)


@lru_cache(maxsize=None)
def trees(size):
    choices = tuple((k, t) for k in range(1, size) for t in trees(k))
    return tuple(forests(size - 1, choices))


def components(size):
    choices = tuple((k, t) for k in range(1, size) for t in trees(k))

    def build(first, total, prefix):
        if total == 0:
            if len(prefix) >= 2 and all(prefix <= prefix[i:] + prefix[:i] for i in range(1, len(prefix))):
                yield tuple(choices[q][1] for q in prefix)
            return
        for index in range(first, len(choices)):
            k = choices[index][0]
            if k > total:
                break
            yield from build(first, total-k, (*prefix, index))

    for first, (k, code) in enumerate(choices):
        if 2*k > size:
            break
        yield from build(first, size-k, (first,))


def materialize(shape):
    p = []

    def tree(code, parent):
        label = len(p)
        p.append(parent)
        for child in code:
            tree(child, label)
        return label

    for comp in shape:
        cycle = [tree(code, -1) for code in comp]
        for i, label in enumerate(cycle):
            p[label] = cycle[(i + 1) % len(cycle)]
    return p


def all_maps(order):
    choices = tuple((k, c) for k in range(2, order + 1) for c in components(k))
    for forest in forests(order, choices):
        yield materialize(forest)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("order", type=int, choices=range(3, 16))
    args = parser.parse_args()
    for p in all_maps(args.order):
        print(*p)


if __name__ == "__main__":
    main()
