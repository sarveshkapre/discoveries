"""Rediscover the example by the product rule, independently of the Lean sums."""

from math import gcd


def primes():
    p = 2
    while True:
        if all(p % d for d in range(2, p)):
            yield p
        p += 1


def digits(m):
    result = []
    for p in primes():
        if not m:
            return result
        m, digit = divmod(m, p)
        result.append(digit)


def smooth(bound, n=1, log=0, diff=0, least=2):
    """Append primes in nondecreasing order, updating L and D by their laws."""
    yield n, log, diff
    place = 1
    for p in primes():
        if p > 7 or n * p > bound:
            break
        if p >= least:
            yield from smooth(bound, n * p, log + place, p * diff + n * place, p)
        place *= p


def main():
    hits = []
    for n, log, diff in smooth(20_000_000):
        left = digits(gcd(log, diff))
        right = digits(diff)
        if sum(left) > sum(right):
            hits.append((n, log, diff, left, right))
    witness = (14_288_400, 88, 242_494_560, [0, 2, 4, 2],
               [0, 0, 0, 0, 0, 1, 0, 0, 2, 1])
    assert witness in hits
    print("n, L, D, digits of gcd(L,D), digits of D")
    for hit in sorted(hits):
        print(hit)


if __name__ == "__main__":
    main()
