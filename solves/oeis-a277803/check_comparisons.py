"""Independent check using only a cube sieve and successive perfect cubes."""

from pathlib import Path
import sys


def read(path):
    return dict(tuple(map(int, line.split()))
                for line in Path(path).read_text(encoding="utf-8").splitlines()
                if line and line[0].isdigit())


def cubefree(limit):
    excluded = set()
    d = 2
    while d**3 <= limit:
        excluded.update(range(d**3, limit+1, d**3))
        d += 1
    return [x for x in range(1, limit+1) if x not in excluded]


def main():
    tables = [read(p) for p in sys.argv[1:]]
    if len(tables) not in (0, 3):
        raise SystemExit("provide no files or b004709.txt b277802.txt b277803.txt")
    count = 10_000
    values = cubefree(2 * count)
    cubes = [t**3 for t in range(1, 2*count + 1)]
    wins = 0
    for i in range(1, count + 1):
        x = values[i-1]
        # The first positive cube divisible by x is at most x**3.
        k = next(cube // x for cube in cubes if cube % x == 0)
        if tables and [t[i] for t in tables] != [x, k, min(x, k)]:
            raise ValueError(f"data disagreement at {i}")
        wins += x < k
        if x > 2*i:
            raise ValueError(f"enumeration bound failed at {i}")
        for split in range(1, 1 + i):
            if split * split >= i - wins:
                break
            if i - wins > split**2 + (2*i)//split:
                raise ValueError(f"bound failed at {i}, {split}")
    print(f"{wins} strict successes and {count-wins} exceptions through index {count}.")
    if tables:
        print("Matched all 30,000 entries in the three supplied files.")


if __name__ == "__main__":
    main()
