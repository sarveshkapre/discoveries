"""Recreate both OEIS tables and test constructed hits with exact arithmetic."""
from hashlib import sha256
from itertools import accumulate
from random import Random


def digest(values):
    return sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


def tables():
    word = []
    for j in range(1, 21):
        word = word + word + [j]
    sums = list(accumulate(word))
    hits = []
    for n, mass in enumerate(sums, 1):
        gap = 2 * n - mass
        assert 0 < gap <= n.bit_length() ** 2
        if n % gap == 0:
            hits.append(n)
    # Comma-joined second columns of the two tables, without a final newline.
    assert digest(sums[:16383]) == "3eec0aff56117af0a55fd199e51287f4a12ffee587469cb6319ffaa4e9d66a34"
    assert digest(hits[:10000]) == "93fdf009ab949f32d76104361b65a943abed79aac0472302d454604be646b934"
    print("Both tables agree.", len(hits), "hits through", len(word))


def deficit(n):
    """Greedily remove whole words. Does not assume the digit formula."""
    result = 0
    while n:
        j = (n + 1).bit_length() - 1
        n -= (1 << j) - 1
        result += j
    return result


def construct(b, seed):
    p = 1 << (24 * b**2).bit_length()
    base = 21 * b**2 - 18 * b
    t = 0
    while base + 5 * (b + 12 * t) + 210 * b <= p:
        base += 5 * (b + 12 * t)
        t += 1
    assert t < b and 210 * b <= p - base <= 275 * b
    rng = Random(seed)
    high = set()
    for i in range(b):
        start = b + 12 * i
        high.update(rng.sample(range(start, start + 12), 8 if i < t else 3))
    r = p - sum(high) - deficit(len(high) + 400)
    assert 104 * b <= r <= 275 * b
    u, v = divmod(r - 79800, 400)
    pad = set(range(u, u + 401)) - {u + 400 - v}
    assert len(pad) == 400 and b // 8 <= min(pad) <= max(pad) < b
    assert sum(pad) == r
    n = sum(1 << j for j in high | pad)
    assert 0 < n < 1 << (13 * b)
    assert deficit(n) == p and n % p == 0
    assert n >> b == sum(1 << (j - b) for j in high)
    return n


if __name__ == "__main__":
    tables()
    for blocks in (4000, 4096, 5555):
        samples = {construct(blocks, seed) for seed in range(3)}
        assert len(samples) == 3
        print(blocks, "blocks,", sorted(x.bit_length() for x in samples), "bits")
