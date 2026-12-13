"""Compare the two sides of A130145 through all 25 published coefficients."""

from itertools import combinations_with_replacement


A130145 = (1, 3, 7, 15, 28, 48, 79, 123, 184, 268, 379, 523, 709, 943,
           1234, 1594, 2032, 2560, 3194, 3946, 4832, 5872, 7082, 8482, 10097)


def normal_forms(n):
    """Count (18)–(20) directly, without using the marked-gap bijection."""
    negative = range(-(2 * n - 1), 0, 2)
    signed = range(-(2 * n - 1), 2 * n, 2)
    index = 2 * n + 1
    count = 0
    for quartet in combinations_with_replacement(negative, 4):
        if index + sum(quartet) - quartet[-1] < 0:
            continue
        for last in signed:
            if quartet[-1] > -abs(last):
                continue
            total = index + sum(quartet) + last
            count += total >= 0 and total % 4 == 0
    for triple in combinations_with_replacement(negative, 3):
        for fourth in signed:
            if triple[-1] > -abs(fourth):
                continue
            for last in range(negative.start, -abs(fourth) - 1, 2):
                total = index + sum(triple) + fourth + last
                count += total >= 0 and total % 4 == 0
    return count


def partition_counts(last):
    counts = [1] + [0] * last
    for weight in (1, 1, 2, 3, 3):
        for j in range(weight, last + 1):
            counts[j] += counts[j - weight]
    return counts


def main():
    partition = partition_counts(len(A130145) - 1)
    for n, expected in enumerate(A130145, 1):
        arrays = normal_forms(n)
        counted = sum(partition[:n])
        assert arrays == counted == expected, (n, arrays, counted, expected)
    print(f"All {len(A130145)} published coefficients agree with direct normal-form counting.")


if __name__ == "__main__":
    main()
