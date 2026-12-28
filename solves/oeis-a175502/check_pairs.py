"""Independently generate Quet's walk through the 1,000 terms in Neretin's table."""
from array import array
from collections import defaultdict, deque
from hashlib import sha256
from math import isqrt

LIMIT = 7_000_000
COUNT = 1000
TABLE = "3f5896d62c774f0a0a9b5f1ae163a26e8e3890c44b79b3b78cd0380ff25f4b1d"


def candidates():
    """Group labels by divisor count. Keep enough labels for any COUNT-step prefix."""
    factor = array("I", [0]) * (LIMIT + 1)
    for p in range(2, isqrt(LIMIT) + 1):
        if not factor[p]:
            # Any prime divisor suffices. Smaller prime divisors may be overwritten.
            factor[p * p::p] = array("I", [p]) * (LIMIT // p - p + 1)
    tau = array("I", [0]) * (LIMIT + 1)
    tau[1] = 1
    buckets = defaultdict(deque)
    buckets[1].append(1)
    for n in range(2, LIMIT + 1):
        p = factor[n] or n
        k, power = n // p, 1
        while k % p == 0:
            k //= p
            power += 1
        d = tau[n] = tau[k] * (power + 1)
        if len(buckets[d]) < COUNT:
            buckets[d].append(n)
    return buckets


def main() -> None:
    groups = candidates()
    used = set()
    values = [groups[1].popleft()]
    last = 1
    for _ in range(1, COUNT):
        # All larger unexamined labels exceed LIMIT, so they cannot improve this minimum.
        x, d = min((q[0], d) for d, q in groups.items()
                   if q and (min(last, d), max(last, d)) not in used)
        used.add((min(last, d), max(last, d)))
        values.append(groups[d].popleft())
        assert values[-1] == x
        last = d
    rows = "".join(f"{i} {x}\n" for i, x in enumerate(values, 1))
    assert sha256(rows.encode("ascii")).hexdigest() == TABLE
    assert len(set(values)) == COUNT and len(used) == COUNT - 1
    for m in range(1, COUNT + 1):
        bound = (2 * (m - 1))**2 + 3
        if bound <= COUNT:
            assert m in values[:bound]
    print(f"Matched all {COUNT} terms and {len(used)} distinct unordered pairs.")


if __name__ == "__main__":
    main()
