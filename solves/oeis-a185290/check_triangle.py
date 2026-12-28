"""Construct the triangle in source order, checking the bounds by integer arithmetic."""

from hashlib import sha256

TABLE = "62567f5d0acaca92417ab7293f02545c04f636bfff1bfc5afaffd47cf914b4ce"


def check(rows=700):
    used = set()
    first = 1
    previous = []
    digest = sha256()
    for n in range(1, rows + 1):
        while first in used:
            first += 1
        row = [first]
        used.add(first)
        for parent in previous:
            lower = row[-1] + parent
            value = lower
            while value in used:
                value += 1
            assert value - lower <= 2 * (lower.bit_length() - 1) + 3
            row.append(value)
            used.add(value)
        for k, value in enumerate(row, 1):
            error = abs(value - (2*n - k - 1) * 2**(k-1))
            assert error <= (n.bit_length() - 1 + 8) * 2**k
            index = (n-1)*n//2 + k
            if index <= 10_000:
                digest.update(f"{index} {value}\n".encode("ascii"))
        previous = row
    assert len(used) == rows*(rows+1)//2
    assert digest.hexdigest() == TABLE
    print("Matched 10,000 published terms and checked", len(used), "entries.")


if __name__ == "__main__":
    check()
