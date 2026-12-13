"""Compare literal partitions, block-minimum masks and labeled Motzkin paths."""
from functools import cache
from math import comb


@cache
def auxiliary(mask):
    if mask == 0:
        return 1
    trailing = (mask & -mask).bit_length() - 1
    upper = mask >> (trailing + 1)
    width = max(0, trailing - 1)
    return sum(comb(width, j) * auxiliary(upper << j) for j in range(width + 1))


def literal_counts(size):
    counts = [0] * (1 << (size - 1))
    last = [1]

    def visit(position, mask):
        if position > size:
            if all(a < b for a, b in zip(last, last[1:])):
                counts[mask] += 1
            return
        for block, old in enumerate(last):
            last[block] = position
            visit(position + 1, mask)
            last[block] = old
        last.append(position)
        visit(position + 1, mask | (1 << (size - position)))
        last.pop()

    visit(2, 0)
    return counts


if __name__ == '__main__':
    heights = [1]
    for size in range(1, 12):
        following = [0] * (len(heights) + 1)
        for height, number in enumerate(heights):
            following[height] += max(1, height) * number
            following[height + 1] += number
            if height:
                following[height - 1] += number
        heights = following
        counts = literal_counts(size)
        assert all(number == auxiliary(i) for i, number in enumerate(counts))
        assert sum(counts) == heights[0]
        print(size, len(counts), heights[0])
