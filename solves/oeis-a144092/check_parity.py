"""Independent binary elimination on the original Hankel matrices. Python 3.10+."""

from hashlib import sha256
from math import comb

TABLE = "b92c9a8ee86e9195bbc711694e7d8adbff1855a806fe38eb9e1cfe27bc6021db"


def odd_det(n, k, coefficients):
    """Rows as bit strings, with column zero in the least significant bit."""
    pivots = {}
    mask = (1 << n) - 1
    for i in range(n):
        row = ((coefficients << k) >> i) & mask
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
        else:
            return False
    return True


def cost(n):
    return (n & -n) + n.bit_count() - 1 if n else 0


def main():
    bound = 160
    coefficients = sum((comb(i, i // 2) % 2) << i for i in range(2 * bound))
    for n in range(1, bound + 1):
        total = 0
        for k in range(n):
            actual = odd_det(n, k, coefficients)
            q = 1 << (k + 1).bit_length()
            predicted = n % q == 0 or (n - 1 - k) % q == 0
            assert actual == predicted, (n, k)
            total += actual
        assert total == cost(n), n
    table = "".join(f"{n} {cost(n)}\n" for n in range(10001))
    assert sha256(table.encode()).hexdigest() == TABLE
    print("12880 determinants matched. A061338 table digest matched through 10000.")


if __name__ == "__main__":
    main()
