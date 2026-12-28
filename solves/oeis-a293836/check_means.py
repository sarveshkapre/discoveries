"""Test the restart law directly against least unused signed magnitudes."""
from hashlib import sha256
from itertools import count


def direct(n, total, used):
    for d in count():
        if d not in used:
            for x in (d, -d):
                if (total + x) % n == 0:
                    return x


def by_residue(n, total, used):
    # Merge the positive and negative arithmetic progressions of candidates.
    p, q = -total % n, total % n
    while True:
        if p <= q:
            if p not in used:
                return p
            p += n
        else:
            if q not in used:
                return -q
            q += n


def test():
    total, used, terms, zeros = 1, {1}, [1], []
    t = 16
    for n in range(2, 108257):
        x = by_residue(n, total, used)
        if n <= 1500:
            assert x == direct(n, total, used)
        if n > t:
            j = n - t
            if j <= t:
                expected = t + 2 * j - 1
            elif j == t + 1:
                expected = t
            else:
                expected = -(t + 2 * (j - t - 1))
            assert x == expected
        terms.append(x)
        total += x
        assert total >= 0 and total % n == 0 and abs(x) not in used
        used.add(abs(x))
        if total == 0:
            zeros.append(n)
        if n == 16 or n == 3 * t + 1:
            assert total == 0 and used == set(range(n))
            t = n
    assert zeros == [6, 7, 16, 49, 148, 445, 1336, 4009, 12028, 36085, 108256]
    data = ",".join(map(str, terms[:64]))
    assert sha256(data.encode("ascii")).hexdigest() == (
        "ee0fb9b91e98ef1a2c115f39a730bd96565879ee59de920c5c780614fd57e859"
    )
    print("Matched 64 published terms. Zeros through", len(terms), zeros)


if __name__ == "__main__":
    test()
