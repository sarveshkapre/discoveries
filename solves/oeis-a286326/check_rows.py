"""Two independent searches and the common digest of the published tables."""
from hashlib import sha256

LIMIT = 10_000
# Rows 2..10000 of https://oeis.org/A286326/b286326.txt and
# https://oeis.org/A097368/b097368.txt, each as 'n value\n'.
DIGEST = "724ea62524452a10e040201a2a02c53096167b9300b12996eac60156ad542e27"


def forward() -> list[int]:
    """Generate square shells of seeds, in order of increasing cost."""
    best = [0] * (LIMIT + 1)
    missing = LIMIT
    for cost in range(1, LIMIT + 1):
        for u, v in ([(cost, a) for a in range(cost + 1)]
                     + [(a, cost) for a in range(cost)]):
            # Test both seeds separately. A large first seed could precede a small one.
            for value in (u, v):
                if value and not best[value]:
                    best[value] = cost
                    missing -= 1
            while u + v <= LIMIT:
                u, v = v, u + v
                if not best[v]:
                    best[v] = cost
                    missing -= 1
        if missing == 0:
            return best
    raise AssertionError("A seed alone reaches every target.")


def row_min(n: int) -> int:
    """Try every column of the signed subtraction row."""
    result = n
    for k in range(1, n):
        a, b = n, k
        while b > 0:
            a, b = b, a - b
        result = min(result, a)
    return result


def main() -> None:
    costs = forward()
    table = sha256()
    for n in range(2, LIMIT + 1):
        r = row_min(n)
        assert r == costs[n], (n, r, costs[n])
        table.update(f"{n} {r}\n".encode("ascii"))
    assert table.hexdigest() == DIGEST
    print(f"Matched both tables for n = 2..{LIMIT} ({LIMIT * (LIMIT - 1) // 2:,} columns).")


if __name__ == "__main__":
    main()
