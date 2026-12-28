"""Level construction and independent integer checks for A294523."""
from hashlib import sha256


def trace(a, m, k):
    number = 1
    for _ in range(k):
        number = 2 * number + m % 2
        m = a[m]
    return number


def build(depth):
    a = [None, 1]
    for k in range(1, depth + 1):
        start = 1 << k
        least = {}
        for m in range(1, start):
            least.setdefault(trace(a, m, k), m)
        for n in range(start, 2 * start):
            first, tail = divmod(n - start, start // 2)
            a.append(least.get(n, start + 2 * tail + first))
    return a


def mirror(n):
    return (3 << (n.bit_length() - 1)) - 1 - n


def check():
    a = build(16)
    # Decimal right column of Sigrist's b-file separated by commas, no newline.
    data = ",".join(map(str, a[1:8193])).encode("ascii")
    assert sha256(data).hexdigest() == (
        "6744cb034cf890573b9e5454d094588eaa22772cf1d38d4307a681b2f894346c"
    )
    assert (a[1], a[2], a[5], a[6]) == (1, 2, 6, 5)
    longest = 0
    for n in range(1, len(a)):
        assert trace(a, a[n], n.bit_length() - 1) == n
        if a[n] > 2:
            assert mirror(a[n]) == a[mirror(n)]
        m = n
        seen = set()
        while m not in (1, 2, 5, 6):
            assert m not in seen
            seen.add(m)
            m = a[m]
        assert (m == 1) == (n & (n + 1) == 0)
        assert (m == 2) == (n > 1 and n & (n - 1) == 0)
        longest = max(longest, len(seen))
    print(f"8192 tabulated values matched, {len(a)-1} indices checked, "
          f"longest preperiod {longest}")


if __name__ == "__main__":
    check()
