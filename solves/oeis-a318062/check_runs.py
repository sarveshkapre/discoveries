"""Compare two independent tests on every grid through height seven."""

from itertools import groupby, product


def valid_runs(word):
    lengths = [len(list(run)) for _, run in groupby(word)]
    return (len(lengths) >= 2 and lengths[0] <= 2 and lengths[-1] <= 2
            and max(lengths) <= 4)


def enumerate_grids(n):
    positions = range(2 * n)
    directions = {(0, 1), (0, -1), (1, 0), (-1, 0), (-1, 1), (1, -1)}
    neighbours = [
        [j for j in positions if (i // 2 - j // 2, i % 2 - j % 2) in directions]
        for i in positions
    ]
    count = 0
    for suffix in product((0, 1), repeat=2 * n - 1):
        word = (0,) + suffix
        valid = all(1 <= sum(word[i] != word[j] for j in neighbours[i]) <= 4
                    for i in positions)
        assert valid == valid_runs(word)
        count += valid
    return count


if __name__ == "__main__":
    counts = [enumerate_grids(n) for n in range(1, 8)]
    assert counts[:4] == [1, 5, 18, 67]
    for k in range(4, len(counts)):
        assert counts[k] == 3*counts[k-1] + 3*counts[k-2] - counts[k-3] - counts[k-4]
    print(counts)
