"""Finite checks of the parent-support condition for the 113-line allocation."""

from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import factorial


holes = range(4)
slots = list(product(range(4), holes))
matchings = list(permutations(holes))


def parent_requirements(order):
    position = {slot: index for index, slot in enumerate(order)}
    requirements = defaultdict(set)
    for matching in matchings:
        path = sorted(enumerate(matching), key=position.__getitem__)
        for index, slot in enumerate(path):
            requirements[slot].add(frozenset(hole for _, hole in path[index:]))
    return requirements


def count_two_hole_orders():
    two_holes = list(product(range(4), range(2)))
    counts = Counter()
    for order in permutations(two_holes):
        position = {slot: index for index, slot in enumerate(order)}
        # For a fixed slot, does the other hole always come on the same side?
        choices = [
            {position[pigeon, hole] < position[other, 1 - hole]
             for other in range(4) if other != pigeon}
            for pigeon, hole in two_holes
        ]
        if all(len(choice) == 1 for choice in choices):
            directions = {position[p, 0] < position[q, 1]
                          for p in range(4) for q in range(4) if p != q}
            assert len(directions) == 1
            counts[directions.pop()] += 1
    return counts


def count_orders_for_one_hole_order():
    # With the prescribed order 0,1,2,3 every pair that can share a matching
    # has a forced order. Equal-pigeon slots impose no direct constraint.
    prerequisites = [
        sum(1 << index for index, (q, k) in enumerate(slots) if k < h and p != q)
        for p, h in slots
    ]
    full = (1 << len(slots)) - 1

    @cache
    def extensions(used):
        if used == full:
            return 1
        total = 0
        for i, required in enumerate(prerequisites):
            bit = 1 << i
            if not (used & bit) and required & used == required:
                total += extensions(used | bit)
        return total

    return extensions(0)


if __name__ == "__main__":
    pigeon_major = parent_requirements(slots)
    hole_major = parent_requirements(sorted(slots, key=lambda slot: slot[1]))
    assert pigeon_major[1, 1] == {frozenset({1, 2, 3}), frozenset({0, 1, 3}),
                                   frozenset({0, 1, 2})}
    assert all(values == {frozenset(range(h, 4))} for (_, h), values in hole_major.items())
    assert count_two_hole_orders() == {True: 720, False: 720}
    total = factorial(4) * count_orders_for_one_hole_order()
    assert total == 15_552_000
    print(f"24 matchings checked. Of 8! two-hole orders, 720 pass per direction.")
    print(f"Four-hole schedules passing the order condition: {total:,} of {factorial(16):,}.")
