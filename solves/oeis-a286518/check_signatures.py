"""Exact finite part of the sharp bound, plus checks against both OEIS tables."""
from functools import cache
from hashlib import sha256
from itertools import product
from math import factorial, prod

NUM, DEN = 1073578368, 536789597
EXTREMAL = (1, 1, 1, 1, 1)


def tau(e):
    return prod(x + 1 for x in e)


def signatures(prefix=(), start=2, limit=55):
    """Nondecreasing factors e_i + 1, with product at most the original limit."""
    if prefix:
        yield prefix
    for b in range(start, limit + 1):
        yield from signatures(prefix + (b - 1,), b, limit // b)


@cache
def spanning(e):
    """Inclusion-exclusion over the prime powers missing from the LCM."""
    return sum((-1)**sum(mask) * 2**(prod(x+1-j for x, j in zip(e, mask))-1)
               for mask in product((0, 1), repeat=len(e)))


@cache
def connected(e):
    """Split off the unique component covering the first prime."""
    ans = spanning(e)
    for mask in range(1, (1 << len(e))-1, 2):
        part = tuple(x for i, x in enumerate(e) if mask >> i & 1)
        rest = tuple(x for i, x in enumerate(e) if not (mask >> i & 1))
        ans -= connected(part) * spanning(rest)
    return ans


@cache
def by_divisors(e):
    """Independently group all subsets by their exact LCM."""
    total = 2**(tau(e)-1)
    for sub in product(*(range(x+1) for x in e)):
        if sub != e:
            total -= by_divisors(tuple(sorted(x for x in sub if x)))
    return total


def partitions(e):
    """Blocks carry exponents. Equal exponents still come from separate primes."""
    if not e:
        yield ()
        return
    for blocks in partitions(e[:-1]):
        yield blocks + ((e[-1],),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (e[-1],),) + blocks[i+1:]


def by_partitions(e):
    return sum((-1)**(len(blocks)-1) * factorial(len(blocks)-1)
               * prod(by_divisors(block) for block in blocks) for blocks in partitions(e))


def certify():
    count = 0
    equality = []
    for e in signatures():
        if e == (1,):
            continue
        count += 1
        a, c = spanning(e), connected(e)
        assert (a, c) == (by_divisors(e), by_partitions(e))
        b = 1 + a - 2**(tau(e)-2)
        assert b > 0 and DEN*c >= NUM*b
        if DEN*c == NUM*b:
            equality.append(e)
        elif c == 2*b:
            print("Ratio 2 for the maximal starter count:", e)
        else:
            assert c > 2*b
    assert equality == [EXTREMAL]
    n = 7*11*13*17*19
    assert n == 323323 and 8*12*14*18*20 - n - 1 <= n
    assert (connected(EXTREMAL), 1 + spanning(EXTREMAL) - 2**30) == (2147156736, 1073579194)
    print(f"Checked {count} composite signatures. Equality only for {EXTREMAL} at maximal budget.")


def signature(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            factors.append(e)
        p += 1
    if n > 1:
        factors.append(1)
    return tuple(sorted(factors))


def starters(n):
    """Divisor sums with exact LCM, by subtracting proper LCM classes."""
    if n == 1:
        return 1
    exact = {1: 1}
    for m in range(2, n+1):
        if n % m:
            continue
        dp = [1] + [0]*n
        for x in range(2, m+1):
            if m % x == 0:
                for t in range(n, x-1, -1):
                    dp[t] += dp[t-x]
        exact[m] = sum(dp) - sum(v for d, v in exact.items() if m % d == 0)
    return exact[n]


def digest(f, size):
    data = "".join(f"{n} {f(n)}\n" for n in range(1, size+1)).encode()
    return sha256(data).hexdigest()


if __name__ == "__main__":
    certify()
    assert digest(lambda n: connected(signature(n)), 10000) == (
        "887536c86dc9463ac6148ff4b16a7b180c3f9926b74eb331143a3e45b6d8d348")
    assert digest(starters, 1259) == (
        "5a83a7afdd5a0cceb830bd2e0f921059ab043370c4986cf01494978d8702b47e")
    print("Matched A286518 through 10,000 and A318670 through 1,259.")
