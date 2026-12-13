"""Check the cubic for the UDUUDU occurrence polynomials with integer arithmetic."""

from collections import Counter, defaultdict
from pathlib import Path
import argparse


PATTERN = (1, -1, 1, 1, -1, 1)


def transition(tail, step):
    letters = tail + (step,)
    return letters[-5:], int(letters == PATTERN)


def path_counts(bound):
    """Independent prefix automaton, imposing the Dyck boundary at each step."""
    states = {(0, (), 0): 1}
    rows = []
    for length in range(2 * bound + 1):
        if length % 2 == 0:
            row = Counter()
            for (height, _, occurrences), count in states.items():
                if height == 0:
                    row[occurrences] += count
            rows.append(row)

        successors = defaultdict(int)
        for (height, tail, occurrences), count in states.items():
            for step in (-1, 1):
                new_height = height + step
                if 0 <= new_height <= 2 * bound - length - 1:
                    new_tail, hit = transition(tail, step)
                    successors[new_height, new_tail, occurrences + hit] += count
        states = successors

    return rows


def add_product(target, left, right, scale=1, delta=0):
    for a, ca in left.items():
        for b, cb in right.items():
            target[a + b + delta] += scale * ca * cb


def cubic_counts(bound):
    """Solve the cubic one z coefficient at a time."""
    forest = [{0: 1}]
    squares = [Counter({0: 1})]
    cubes = [Counter({0: 1})]
    for n in range(1, bound + 1):
        # F = 1 + zF² + (t-1)(z²+z³)(F²-F) - (t-1)z³F³.
        row = Counter(squares[n - 1])
        for i in (2, 3):
            if n >= i:
                for weight, sign in ((0, -1), (1, 1)):
                    add_product(row, squares[n - i], {0: 1}, sign, weight)
                    add_product(row, forest[n - i], {0: 1}, -sign, weight)
        if n >= 3:
            add_product(row, cubes[n - 3], {0: 1}, 1)
            add_product(row, cubes[n - 3], {0: 1}, -1, 1)

        forest.append(row)
        squares.append(Counter())
        cubes.append(Counter())
        for i in range(n + 1):
            add_product(squares[n], forest[i], forest[n - i])
        for i in range(n + 1):
            add_product(cubes[n], forest[i], squares[n - i])

    return forest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=35)
    parser.add_argument("--oeis-table", type=Path)
    args = parser.parse_args()

    paths = path_counts(args.bound)
    algebraic = cubic_counts(args.bound)
    assert paths == algebraic
    assert paths[:7] == [
        Counter({0: 1}),
        Counter({0: 1}),
        Counter({0: 2}),
        Counter({0: 5}),
        Counter({0: 13, 1: 1}),
        Counter({0: 37, 1: 5}),
        Counter({0: 112, 1: 19, 2: 1}),
    ]
    if args.oeis_table is not None:
        official = [
            int(line.split()[1])
            for line in args.oeis_table.read_text().splitlines()
            if line.strip() and not line.startswith("#")
        ]
        flattened = [
            row[k] for n, row in enumerate(paths) for k in range(max(0, n // 2 - 1) + 1)
        ]
        assert flattened == official[: len(flattened)]
        print(f"also matched {len(flattened)} entries of the OEIS table")
    print(f"the two independent calculations agree through semilength {args.bound}")


if __name__ == "__main__":
    main()
