"""Independent small elections, the OEIS fixed-k rule and the large-n construction."""
from math import isqrt
from pathlib import Path
import sys


def direct(n, k):
    """Try every possible number of supporters in every district, keeping each margin."""
    d, r = divmod(n, k)
    best = {0: 0}
    for size in [d] * (k - r) + [d + 1] * r:
        new = {}
        for margin, cost in best.items():
            for votes in range(size + 1):
                score = (2 * votes > size) - (2 * votes < size)
                key = margin + score
                new[key] = min(new.get(key, n + 1), cost + votes)
        best = new
    return min(cost for margin, cost in best.items() if margin > 0)


def fixed(n, k):
    """Pontus von Brömssen's fixed-k strategy from A380378."""
    d, r = divmod(n, k)
    wins = k // 2 + 1
    tie = 0
    if k % 2 == 0 and (d % 2 == 0 or r > 0):
        wins -= 1
        tie = (d + 1) // 2
    return tie + wins * (d // 2 + 1) + (d % 2) * max(0, wins - (k - r))


def minimum(n):
    # The lower bound 8V-2n >= k+2d+3 permits discarding larger k.
    guess = fixed(n, min(n, isqrt(2 * n) | 1))
    return min(fixed(n, k) for k in range(1, min(n, 8*guess - 2*n) + 1))


def check_construction(n):
    z = isqrt(2*n)
    s = z + 3
    r = isqrt(s*s - 2*s - 2*n)
    v = (s + 3 - r) // 4
    u = s - 2*v
    g = 4*u*v - n - s
    assert v >= 1 and 0 <= g < u
    assert (u + g)*(2*v - 1) + (u - 1 - g)*2*v == n
    assert (4*u*v - n)**2 >= 2*n
    assert 4*u*v - n <= z + 11 + 4*r


if __name__ == "__main__":
    for n in range(1, 51):
        actual = [direct(n, k) for k in range(1, n + 1)]
        assert actual == [fixed(n, k) for k in range(1, n + 1)]
        assert min(actual) == minimum(n)
        assert 4*min(actual) > n and (4*min(actual) - n)**2 >= 2*n
    for n in range(131072, 141072):
        check_construction(n)
    for exponent in range(6, 101):
        for delta in (-1, 0, 1):
            check_construction(10**exponent + delta)
    print("All district counts through 50 voters and 10285 large constructions passed.")
    if len(sys.argv) == 2:
        values = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()
                  if line.strip() and not line.lstrip().startswith("#")]
        for i, (index, votes) in enumerate(values, 1):
            assert int(index) == i and minimum(i) == int(votes), (index, votes)
        assert len(values) >= 10000
        print(f"Matched {len(values)} table entries.")
