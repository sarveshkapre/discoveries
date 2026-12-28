"""Independent finite checks. No third-party packages or network needed."""

from bisect import bisect_right
from hashlib import sha256

# Normalized rows of https://oeis.org/A132077/b132077.txt
# (one ASCII space, LF endings, no comments or blank lines).
PUBLISHED = "5c8c2441f8bbb60d60bac30206fd69b6be03f104961e6ddf5e2346cf84b5cb3a"


def run(limit=250_000):
    tau = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            tau[m] += 1
    hits = [m for m in range(1, limit + 1) if len(set(str(m))) == tau[m]]
    rows = "".join(f"{i} {m}\n" for i, m in enumerate(hits[:10_000], 1))
    assert sha256(rows.encode("ascii")).hexdigest() == PUBLISHED

    primes = [i for i in range(2, limit + 1) if tau[i] == 2]
    main = set()
    count = 0
    for p in primes:
        if p**4 > limit:
            break
        k = bisect_right(primes, limit // p**4)
        count += k
        main.update(p**4 * q for q in primes[:k])
    assert len(main) == count
    diagonal = {p**5 for p in primes if p**5 <= limit}
    ninth = {p**9 for p in primes if p**9 <= limit}
    ten = {i for i, d in enumerate(tau) if d == 10}
    assert ten == (main - diagonal) | ninth

    # No number in this prefix has ten distinct digits. Test the all-digit
    # case separately. Ten digits used once sum to 45, so seek longer examples.
    large = [31**4 * q for q in primes if q != 31 and len(set(str(31**4 * q))) == 10]
    assert large
    print(f"10,000 rows matched. Checked divisor classification to {limit:,}.")
    print(f"Found {len(large)} examples using every digit, including {large[0]}.")


if __name__ == "__main__":
    run()
