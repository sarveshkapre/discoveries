"""Exact last-exit count for A331562 and independent word-count checks."""

from functools import cache
from math import comb


def count_rows(copies, max_letters, modulus=None):
    """Return counts for rows 0 through max_letters at one positive column."""
    if copies == 0:
        return [1] * (max_letters + 1)
    effective_total = copies - 1

    @cache
    def vertex_weight(left, right):
        if min(left, right) < 0 or left + right > effective_total:
            return 0
        result = comb(effective_total, left) * comb(effective_total - left, right)
        return result if modulus is None else result % modulus

    # Phases across a cut: before the start, inside the start-to-end interval,
    # and after the end. The reverse of each strict start-to-end word is counted
    # by doubling the 0→1 transition. A 0→2 transition marks equal endpoints.
    prefixes = [{0: 1}, {}, {}]
    counts = [1]
    for _ in range(max_letters):
        ending = sum(
            weight * vertex_weight(left - (phase == 2), 0)
            for phase, row in enumerate(prefixes)
            for left, weight in row.items()
        )
        counts.append(ending if modulus is None else ending % modulus)
        following = [{}, {}, {}]
        for phase, row in enumerate(prefixes):
            for next_phase in range(phase, 3):
                low = 0 if next_phase == 1 else 1
                for left, weight in row.items():
                    left_count = left - (phase == 2)
                    scale = 2 if (phase, next_phase) == (0, 1) else 1
                    # Right exits have one extra on the oriented interval.
                    # If the terminal is still ahead, remove the forced last exit.
                    right_shift = (next_phase == 1) - (next_phase < 2)
                    high = effective_total - left_count - right_shift
                    for right in range(low, high + 1):
                        contribution = scale * weight * vertex_weight(left_count, right + right_shift)
                        if contribution:
                            following[next_phase][right] = following[next_phase].get(right, 0) + contribution
        if modulus is not None:
            following = [
                {index: value % modulus for index, value in row.items() if value % modulus}
                for row in following
            ]
        prefixes = following
    return counts


def direct_count(letters, copies):
    """Count literal words by memoizing the remaining multiplicities."""
    @cache
    def suffix(remaining, last):
        if not any(remaining):
            return 1
        indices = range(letters) if last is None else range(max(0, last - 1), min(letters, last + 2))
        return sum(
            suffix(remaining[:index] + (remaining[index] - 1,) + remaining[index + 1:], index)
            for index in indices
            if remaining[index]
        )

    return suffix((copies,) * letters, None)


def check():
    literal_checks = 0
    for copies, max_letters in [(0, 10), (1, 10), (2, 8), (3, 7), (4, 6), (5, 6), (6, 5)]:
        for letters, actual in enumerate(count_rows(copies, max_letters)):
            expected = direct_count(letters, copies)
            assert actual == expected, (letters, copies, actual, expected)
            literal_checks += 1
    reference = [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 6, 2, 1, 1, 1, 20, 12, 2,
                 1, 1, 1, 70, 92, 26, 2, 1, 1, 1, 252, 780, 506, 48, 2, 1, 1,
                 1, 924, 7002, 11482, 2288, 86, 2, 1, 1, 1, 3432, 65226, 284002, 135040,
                 10010, 148, 2, 1, 1, 1, 12870, 623576, 7426610, 8956752, 1543862, 41618, 250, 2, 1]
    rows = [count_rows(copies, 10) for copies in range(11)]
    actual = [rows[total - row][row] for total in range(11) for row in range(total + 1)]
    assert actual == reference
    print(f"{literal_checks} independent word counts and {len(reference)} OEIS terms agree", flush=True)
    towers = 0
    tests = [(p, r, n) for p in (5, 7, 11, 13, 17, 19) for r in (1, 2)
             for n in (1, 2, 3, 4, 5) if n * p**r <= 150]
    tests.append((5, 3, 1))
    for p, r, n in tests:
        modulus = p ** (3 * r)
        lower_column = n * p ** (r - 1)
        upper_column = n * p**r
        # The two prefix transfers have dimensions 3 * copies - 1.
        # Cayley–Hamilton then propagates the initial comparisons at all rows.
        limit = 3 * (lower_column + upper_column)
        lower = count_rows(lower_column, limit, modulus)
        upper = count_rows(upper_column, limit, modulus)
        for letters, (lo, hi) in enumerate(zip(lower, upper)):
            assert hi == lo, (letters, p, r, n, lo, hi)
            towers += 1
    print(f"{towers} exact comparisons certify every row for {len(tests)} scale pairs", flush=True)


if __name__ == '__main__':
    check()
