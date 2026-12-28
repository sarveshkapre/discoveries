"""Check Sigrist's first 1000 terms independently, then test the block count."""
from hashlib import sha256


# Hash of the 1000 right-hand entries, ASCII decimal, comma separated, no newline.
TABLES = {
    2: (46, "6aab314fab1fafdbc7ac98b281a7de1d5936cc4ac504a1dcd8d025641bd7a380"),
    3: (171, "eb385874d37a2cc734b7427f85ea0c2949ba18471c25b50dc541299d9b74ef19"),
}


def leading(y, x):
    while y < x:
        y *= 10
    while 10 * x <= y:
        x *= 10
    return y // x


def reference(d):
    used = {1}
    values = [1]
    while len(values) < 1000:
        y = 1
        while y in used or leading(y, values[-1]) != d:
            y += 1
        values.append(y)
        used.add(y)
    return values


def check(d, seed, digest):
    values = reference(d)
    assert sha256(",".join(map(str, values)).encode()).hexdigest() == digest
    w, num, den = (3, 4, 7) if d == 2 else (2, 3, 4)
    used = set(values[:seed])
    m = 1
    max_error = 0
    for i in range(100_000):
        while m in used:
            m += 1
        for j in range(w):
            y = m * d**j
            n = seed + w*i + j
            assert y not in used
            if n < len(values):
                assert values[n] == y
            used.add(y)
        discrepancy = abs(den*i - num*(m - 1))
        max_error = max(discrepancy, max_error)
        assert discrepancy**2 <= (2*den*(seed + 2))**2 * (m - 1)
    print(f"digit {d}: 1000 greedy terms, 100000 blocks, "
          f"max absolute discrepancy {max_error}/{den}")


if __name__ == "__main__":
    for digit, (offset, checksum) in TABLES.items():
        check(digit, offset, checksum)
