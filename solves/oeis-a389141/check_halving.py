"""Independent string-based traversal of every legal block, with optional OEIS checks."""

import sys
from pathlib import Path


def successors(n):
    digits = str(n)
    for end, last in enumerate(digits, 1):
        if last not in "02468":
            continue
        for start in range(end):
            if digits[start] != "0":
                half = int(digits[start:end]) // 2
                yield int(f"{digits[:start]}{half}{digits[end:]}")


def goal(n):
    if n % 5:
        return 1
    return 5 if n % 25 else 15


def compare(path, values):
    index = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        i, v = map(int, line.split())
        index += 1
        if i != index or values[i] != v:
            raise ArithmeticError((path, i, v, values[i]))
        if i == 10_000:
            print(f"Matched {i} entries in {path.name}.")
            return
    raise ValueError(f"Incomplete table in {path}")


def main():
    minima = [0]
    for n in range(1, 680_001):
        # Any replacement shortens the string or decreases it lexicographically.
        minima.append(min((minima[m] for m in successors(n)), default=n))

    first = [0]
    for n in range(1, 10_001):
        if minima[68*n] != goal(n):
            raise ArithmeticError(("universal", n))
        first.append(next(k for k in range(1, 69) if minima[k*n] == goal(n)))

    bad = [n for n in range(2, 680_001, 2) if n % 5 and minima[n] != 1]
    if len(bad) != 24 or max(bad) != 806 or any(minima[n] != 3 for n in bad):
        raise ArithmeticError(bad)
    if any(all(minima[k*n] == goal(n) for n in (1, 3, 15)) for k in range(1, 68)):
        raise ArithmeticError("A smaller constant passed all three obstruction tests.")
    if first[4000] != 3 or set(first[4001:]) != {1, 2, 4}:
        raise ArithmeticError("Unexpected last exception.")
    print("Checked 680000 terminal minima and 10000 first multipliers.")
    print("Even nonmultiples of five with minimum three:", bad)
    if len(sys.argv) == 3:
        compare(Path(sys.argv[1]), minima)
        compare(Path(sys.argv[2]), first)


if __name__ == "__main__":
    main()
