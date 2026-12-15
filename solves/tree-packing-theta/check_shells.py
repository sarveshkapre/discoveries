"""Compare all small cycle energies with the exact counts of balanced root coordinates."""
from collections import Counter
from itertools import product
from math import factorial, isqrt, prod


def root_shells(vertices, budget):
    # The entries in A_(vertices-1) sum to zero. At budget eight, each entry
    # is among -2,-1,0,1,2. Count by the multiset of nonzero entries.
    result = Counter()
    for a, b, c, d in product(range(vertices + 1), repeat=4):
        zeros = vertices - a - b - c - d
        energy = 4 * a + b + c + 4 * d
        if zeros >= 0 and 2 * a + b == c + 2 * d and energy <= budget:
            result[energy] += factorial(vertices) // prod(map(factorial, (a, b, zeros, c, d)))
    return result


def cycle_shells(vertices, budget):
    # Two disjoint paths of lengths i and N-i reach the pinned value x_i.
    # Cauchy-Schwarz on each gives total energy >= N*x_i^2/(i*(N-i)).
    box = []
    for i in range(1, vertices):
        bound = isqrt(budget * i * (vertices - i) // vertices)
        box.append(range(-bound, bound + 1))
    result = Counter()
    for x in product(*box):
        energy = sum((a-b)**2 for a, b in zip((0,) + x, x + (0,)))
        if energy <= budget:
            result[energy] += 1
    return result


if __name__ == "__main__":
    for n in range(2, 7):
        counts = cycle_shells(n + 1, 8)
        assert counts == root_shells(n + 1, 8) and counts[2] == n * (n + 1)
        print(f"rank {n}, unweighted energies 0,2,4,6,8: " + ", ".join(str(counts[k]) for k in range(0, 9, 2)))
