"""Compute the original signed rows over the integers before taking absolute values."""

from math import comb


def check_rows(limit: int = 100) -> None:
    row = [1]
    sums = [1]
    for n in range(1, limit + 1):
        c, remainder = divmod(comb(3 * n, n), 2 * n + 1)
        assert remainder == 0
        # Coefficients of N_{n-1}(x) - C_n (1-x)^(2n+1).
        numerator = [-c * (-1) ** k * comb(2 * n + 1, k) for k in range(2 * n + 2)]
        for k, value in enumerate(row):
            numerator[k] += value
        assert numerator[0] == 0
        row = numerator[1:]
        assert all((-1) ** k * value >= 0 for k, value in enumerate(row))
        sums.append(sum(map(abs, row)))
        if n >= 2:
            assert n * (2 * n + 1) * sums[n] == (
                (4 * n - 3) * (13 * n - 4) * sums[n - 1]
                + 6 * (3 * n - 1) * (3 * n - 2) * sums[n - 2]
            )
    assert sums[:2] == [1, 7]
    print(f"Signed rows 0 through {limit} agree. Initial sums {sums[:6]}")


if __name__ == "__main__":
    check_rows()
