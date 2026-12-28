"""Literal copy-and-append check, independent of the small Lean certificate."""

from hashlib import sha256
from itertools import accumulate, islice
from math import isqrt

# Robert Israel's A094186 and A267379 tables. Ignore comments and blank lines.
BITS = "ddd95e403ee5cbbab1aee8e88a0620a1eb14e234b93eb88b8468c3c474928ac2"
ONES = "1b47021a649b170a35be6790017a59db22398d92097e8b36293fcd0d007a579f"
SUMS = (0, 4, 36, 358, 3576, 34908, 356258, 3621799, 35807401, 352047694, 3495167093)


def digest(items):
    data = "".join(f"{i} {b}\n" for i, b in enumerate(islice(items, 10_000), 1))
    return sha256(data.encode("ascii")).hexdigest()


def stop(k):
    return 2 + k * (k + 1) // 2


def check():
    word = bytearray((0, 1))
    for k in range(1, stop(110) + 1):
        word.extend(word[:k])
    assert len(word) == stop(stop(110))
    assert digest(word) == BITS
    assert digest(i for i, b in enumerate(word, 1) if b) == ONES

    # Only the first 141,422 partial sums are needed for the powers of ten.
    sums = list(accumulate(word[:141_422], initial=0))
    for j, expected in enumerate(SUMS):
        n = 10**j
        if n < len(sums):
            actual = sums[n]
        else:
            k = (isqrt(8 * (n - 2) + 1) - 1) // 2
            actual = 1 + sum(sums[:k + 1]) + sums[n - stop(k)]
        assert actual == expected, (j, actual, expected)
    print("Both tables matched, as did all 11 published prefix sums.")

    # Exhaust both starting intervals. The proof needs 2*maximum <= length.
    for a, b, m in ((1000, -350, 35), (-1000, 362, 110)):
        length = stop(stop(m))
        maximum = d = 0
        for bit in islice(word, length):
            d += a * bit + b
            if d > maximum:
                maximum = d
        assert 2 * maximum <= length
        print(f"Length {length:,}, maximum deviation {maximum:,}, "
              f"ones {word.count(1, 0, length):,}")


if __name__ == "__main__":
    check()
