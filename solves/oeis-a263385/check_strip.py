"""Direct permanent counts. No recurrence, colour decomposition or network needed."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys


def counts(width, height):
    """Enumerate all prefix sizes using the same sweep over a semi-infinite strip."""
    states = {0: 1}
    yield 1
    for row in range(height):
        for col in range(width):
            destinations = []
            for r in range(max(row - 2, 0), row + 3):
                for c in range(width):
                    distance = abs(r - row) + abs(c - col)
                    legal = 1 <= distance <= 2 if width == 1 else distance == 2
                    if legal:
                        destinations.append(1 << (width * r + c))
            ways = defaultdict(int)
            for used, count in states.items():
                for bit in destinations:
                    if not used & bit:
                        ways[used | bit] += count
            states = ways

        # All targets in rows at most row - 2 have now seen their last source.
        past = (1 << (width * max(row - 1, 0))) - 1
        states = {used: v for used, v in states.items() if used & past == past}
        # For this finite strip, every destination has to be inside the prefix.
        yield states.get((1 << (width * (row + 1))) - 1, 0)


def compare(table, digest, values, first):
    data = table.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected edition of {table.name}")
    pairs = [tuple(map(int, line.split())) for line in data.splitlines()
             if line.strip() and not line.startswith(b"#")]
    assert pairs == list(enumerate(values[first:], first))
    print(f"{table.name} matches all {len(pairs)} rows.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active.")
    b = list(counts(1, 1000))
    a = list(counts(2, 211))[1:]  # a(n) uses n+1 rows
    assert b[:5] == [1, 0, 1, 2, 4]
    assert a == [x*x for x in b[1:212]]
    for n in range(5, len(b)):
        assert b[n] == sum(b[n-4:n]) - b[n-5]
    weights = (0, 5, 15, 35, 25, 5, -5, -25, -35, -15, -5, 0, 1)
    for n in range(13, len(a)):
        assert a[n] == sum(w*a[n-j] for j, w in enumerate(weights, 1))

    u = [443386, 1436307, 3186178, 4932875, 2886353, 78008, -1770455,
         -4286007, -4593738, -1898879, -566341, 38040, 114249]
    assert [sum(w*a[n+j] for j, w in enumerate(u))
            for n in range(13)] == [0]*12 + [1824]
    print("Direct counts, square identity, both recurrences and certificate agree.")
    if len(sys.argv) == 2:
        root = Path(sys.argv[1])
        compare(root / "b263385.txt",
                "d25d0cdd36aa4ffbbe8cac044895970f374c6d88489301633575a60a15ea471e", a, 1)
        compare(root / "b033305.txt",
                "4073d62c58110a5dc7b6c30d663a84dc22d81988ade8eaf02f35eba25e57b794", b, 0)
    elif len(sys.argv) > 2:
        raise SystemExit("usage: python3 check_strip.py [directory-with-b-files]")


if __name__ == "__main__":
    main()
