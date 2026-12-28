"""Independent finite checks for Mitchell's two sequences. Python 3.9+."""

from hashlib import sha256
from math import prod


def signed_subset_sum(width):
    """Coefficients of the truncated product of (1 - x^k) by subset sums."""
    coeff = [1] + [0] * (width - 1)
    for k in range(1, width):
        for j in range(width - 1, k - 1, -1):
            coeff[j] -= coeff[j - k]
    return sum(c * 10**j for j, c in enumerate(coeff))


def check_decimal():
    width = 300
    # SHA-256 over the 300 values from each b-file as one byte per digit.
    expected = [
        "699efec081c25471696e88b68dcd00626098c2c1627f0e6092ad16c3f9a39227",
        "4503afbdf2b0f73eb4eabb00cf141546f649e61c4ef494262ef06b5a09c74a91",
    ]
    signed = signed_subset_sum(width)
    for parity, digest in enumerate(expected):
        p = prod(10**k - 1 for k in range(1, width + parity + 1))
        low = p % 10**width
        assert low == ((-1)**parity * signed) % 10**width
        digits = bytes(map(int, str(low).zfill(width)[::-1]))
        assert sha256(digits).hexdigest() == digest
    print("Matched both 300-digit tables by multiplication and subset sums.")


def check_radix(b):
    values = [1]
    for k in range(1, 67):
        values.append(values[-1] * (b**k - 1))
    for n in range(65):
        x, y, z = values[n:n+3]
        w = b ** (n + 1)
        assert x % w == z % w
        assert x // w % b != z // w % b
        for i in range(n + 1):
            assert (x // b**i % b) + (y // b**i % b) == b - (i > 0)


if __name__ == "__main__":
    check_decimal()
    for base in range(2, 37):
        check_radix(base)
    print("Sharpness and complements passed in bases 2–36 through product index 64.")
