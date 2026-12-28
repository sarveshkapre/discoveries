"""Check all maximizers and the four relative-drop intervals with integer arithmetic."""
from math import comb


def coefficient(n, k):
    """Choose the quadratic terms, then the linear terms, then weight the constants."""
    return sum(
        comb(n, q) * comb(n - q, k - 2 * q) * 2 ** (n - k + q)
        for q in range(max(0, k - n), k // 2 + 1)
    )


def main():
    exceptions = {1: [0], 2: [2], 4: [2, 3]}
    bands = [(47, 60), (1, 13), (139, 150), (93, 105)]
    row = [1]
    for n in range(1, 2001):
        prev = [0, 0] + row + [0, 0]
        row = [2 * prev[k + 2] + prev[k + 1] + prev[k] for k in range(2 * n + 1)]
        if n <= 40:
            assert row == [coefficient(n, k) for k in range(2 * n + 1)]
        best = max(row)
        maxima = [k for k, value in enumerate(row) if value == best]
        m = (3 * n + 1) // 4
        assert maxima == exceptions.get(n, [m]), (n, maxima)
        if n >= 8:
            lo, hi = bands[n % 4]
            drop = 100 * (2 * n - m + 1) * (best - row[m - 1])
            assert lo * best < drop < hi * best
            assert all(row[i - 1] < row[i] for i in range(1, m + 1))
            assert all(row[i - 1] > row[i] for i in range(m + 1, 2 * n + 1))
    assert (coefficient(6, 4), coefficient(6, 5)) == (780, 732)
    print("Checked rows 1 through 2000 and the multinomial expansion through 40.")


if __name__ == "__main__":
    main()
