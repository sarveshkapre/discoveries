"""Three independent counts for Amdeberhan's identities, with exact integers."""

from hashlib import sha256
from pathlib import Path
from sys import argv


def literal(limit, s):
    count = [0] * (limit + 1)
    bound = 4 * limit - 1
    # For each (u,v) the lower corner has a=b=0. Raising a by one
    # increases r by u, and raising b by one increases r by v.
    for u in range(1, bound + 1, 2):
        for v in range(1, (bound - s*u)//(u+s) + 1, 2):
            start, rem = divmod(u*v + s*(u+v) + 1, 4)
            assert rem == 0
            for row in range(start, limit + 1, u):
                for r in range(row, limit + 1, v):
                    count[r] += 1
    return count


def double_series(limit):
    """Expand the original left side of MO 504290 through q^(2*limit)."""
    coeff = [0] * (2*limit + 1)
    for n in range(1, 2*limit):
        for k in range(1, min(n, 2*limit-n) + 1):
            for first in range(n+k, 2*limit+1, 2*n):
                sign = 1
                for j in range(first, 2*limit+1, 2*k-1):
                    coeff[j] += sign
                    sign = -sign
    return coeff[::2]


def divisors(limit):
    """Divisor sieve with the +1 retained in both weights."""
    count = [0] * (limit + 1)
    for d in range(1, 4*limit, 2):
        sign = 1 if d % 4 == 3 else -1
        for n in range(d, 4*limit, 2*d):
            if n % 4 == 3:
                count[(n+1)//4] += sign * ((d+1)//2)
    return count


def main():
    first, second = literal(1000, 1), literal(1000, 3)
    target = divisors(10000)
    assert (first[4], second[4], target[4]) == (11, 5, 6)
    assert [a-b for a, b in zip(first, second)] == target[:1001]
    assert double_series(150) == target[:151]
    print("1000 literal counts and 150 double-series coefficients agree.")

    # A053091 is a separate sequence with a recorded divisor formula.
    # This table comparison does not assume a polyomino bijection.
    text = "".join(f"{r} {target[r]}\n" for r in range(1, 10001))
    assert sha256(text.encode()).hexdigest() == (
        "d543c923b9c2f6cd031305702af4b9e06ede37cdb51c1f9c4bc70f6d2727791d")
    if len(argv) > 1:
        assert text == Path(argv[1]).read_text().rstrip() + "\n"
    print("All 10000 terms of the published A053091 table agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    main()
