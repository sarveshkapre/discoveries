"""Build by greedily choosing parity, independently invert the endpoints."""
from bisect import bisect_left
from math import isqrt
from pathlib import Path
import sys


def generate(n):
    a = [0]
    i = 1
    while len(a) <= n:
        first = a[-1] + 1
        if first % 2 != i % 2:
            first += 1
        a.append(first)
        # At this point a[i] is known, including both initial singleton runs.
        a.extend(first + 2*j for j in range(1, a[i]))
        i += 1
    return a


def series(n, terms=32):
    # Only for reporting the observed error. The proof does not use floats.
    x, c, exponent = n, 1.0, 0.5
    value = 0.0
    for _ in range(terms):
        x **= .5
        value += c*x
        c /= 2*(1+exponent)
        exponent /= 2
    return value


def main():
    a = generate(1_000_000)
    endpoints = [0]
    while endpoints[-1] < len(a) - 1:
        i = len(endpoints)
        endpoints.append(endpoints[-1] + a[i])
    total = 0
    for n in range(1, len(a)):
        k = bisect_left(endpoints, n)
        assert a[n] == 2*n-k
        assert a[n] % 2 == k % 2 and a[n] > a[n-1]
        assert n <= k*k <= 4*n
        if n < len(endpoints):
            total += k
            assert endpoints[n] + total == n*(n+1)
    for n in (10, 1000, 1000000):
        k = 2*n-a[n]
        assert k >= isqrt(n)
        print(f"{n=}, term={a[n]}, run={k}, run minus 32-term series={k-series(n):.6f}")
    if len(sys.argv) == 2:
        rows = [tuple(map(int, s.split())) for s in Path(sys.argv[1]).read_text().splitlines()
                if s.strip() and not s.lstrip().startswith('#')]
        assert rows == list(enumerate(a[1:1001], 1))
        print("Matched the published table of 1000 terms")


if __name__ == "__main__":
    main()
