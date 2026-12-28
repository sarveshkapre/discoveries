"""Enumerate the two-row board directly, then test both recurrences offline."""

from hashlib import sha256


def direct(n: int) -> int:
    # Consecutive pairs are the two sites in a column.
    choices = []
    for i in range(2 * n):
        choices.append([j for j in (i - 2, i ^ 1, i + 2) if 0 <= j < 2 * n])
    arrivals = [0] * (2 * n)

    def visit(source: int) -> int:
        if source == 2 * n:
            return 1
        count = 0
        for destination in choices[source]:
            if arrivals[destination] < 2:
                arrivals[destination] += 1
                count += visit(source + 1)
                arrivals[destination] -= 1
        return count

    return visit(0)


def check() -> None:
    side = [1, 1, 4]
    for _ in range(3, 211):
        side.append(3 * side[-1] - side[-3])
    totals = [a * a for a in side]
    exact = [direct(n) for n in range(8)]
    assert exact == totals[:8]
    print("Direct boards n = 0 through 7:", exact)

    # Coefficients of the proposed denominator and numerator.
    den = [1, -9, 3, 25, -9, -3, 1]
    num = [0, 1, 7, -20, 8, 2, -1]
    for n in range(1, len(totals)):
        term = sum(d * totals[n - j] for j, d in enumerate(den) if j < n)
        assert term == (num[n] if n < len(num) else 0)

    # Comma-separated values only, from Hardin's b-file for n = 1,...,210.
    payload = ",".join(map(str, totals[1:])).encode("ascii")
    assert sha256(payload).hexdigest() == (
        "c00511d1e67b255c14531a72a430c722cf0c965714d9063146d5f7f3c8676ace"
    )
    print("All 210 table entries and numerator coefficients matched.")


if __name__ == "__main__":
    check()
