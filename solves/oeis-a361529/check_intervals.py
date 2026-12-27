"""Count by intervals cut out by the first block, independently of Kreweras's formula."""
from collections import Counter
from functools import lru_cache


@lru_cache(None)
def partitions(n):
    """Map each set of used sizes (as a bit mask) to a multiplicity."""
    if n == 0:
        return {0: 1}
    counts = Counter()
    for size in range(1, n + 1):
        bit = 1 << size
        for mask, ways in gaps(n - size, size).items():
            if not mask & bit:
                counts[mask | bit] += ways
    return counts


@lru_cache(None)
def gaps(total, number):
    """Fill ordered gaps, excluding repeats within and across the intervals."""
    if number == 1:
        return partitions(total)
    counts = Counter()
    for left in range(total + 1):
        for mask, ways in partitions(left).items():
            for rest, more in gaps(total - left, number - 1).items():
                if not mask & rest:
                    counts[mask | rest] += ways * more
    return counts


def main():
    values = [sum(partitions(n).values()) for n in range(37)]
    assert values[:10] == [1, 1, 1, 4, 5, 11, 43, 64, 137, 253]
    assert values[-1] == 76820589073
    for modulus, period in [(2, 4), (3, 18)]:
        residues = [v % modulus for v in values]
        for t in range(1, period):
            assert residues[t:] != residues[:-t]
        assert residues[period:] == residues[:-period]
    print(",".join(map(str, values)))


if __name__ == "__main__":
    main()
