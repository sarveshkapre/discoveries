"""Compare exact counts from the two continuation recurrences for Class 129."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache


@cache
def left(steps, gaps, fresh):
    if steps == 0:
        return 1
    seen_choices = (len(gaps) + 1) * left(steps - 1, (), fresh + 1)
    unused_choices = sum(
        left(steps - 1, (*gaps[:i], offset), fresh + 1)
        for i, width in enumerate(gaps)
        for offset in range(width)
    )
    fresh_choices = sum(
        left(steps - 1, (*gaps, offset), fresh - offset)
        for offset in range(fresh)
    )
    return seen_choices + unused_choices + fresh_choices


@cache
def right(steps, gap, high):
    if steps == 0:
        return 1
    lower_choices = sum(right(steps - 1, new_gap, high + 1)
                        for new_gap in range(1, gap + 1))
    higher_choices = sum(right(steps - 1, offset, high - offset + 1)
                         for offset in range(high))
    return lower_choices + higher_choices


def without_repeats(previous, limit):
    """Apply the one-step transition to the table indexed by total and fresh."""
    column_sums = [0] * (limit + 2)
    table = [[]]
    for total in range(1, limit + 1):
        for fresh in range(1, total + 1):
            column_sums[fresh] += previous[total][fresh]
        prefix_sum = 0
        row = [0]
        for fresh in range(1, total + 1):
            prefix_sum += previous[total][fresh]
            row.append(prefix_sum + column_sums[fresh + 1])
        table.append(row)
    return table


def left_counts(max_length):
    # The total is the number of unused legal choices. The second coordinate
    # counts those above the running maximum. Both are positive and fresh <= total.
    continuations = [[]] + [[0] + [1] * total for total in range(1, max_length + 1)]
    repeat_marker = [[]] + [[0] * (total + 1) for total in range(1, max_length + 1)]
    counts = [1, 1]
    for limit in range(max_length - 1, 0, -1):
        next_marker = without_repeats(repeat_marker, limit)
        for total in range(1, limit + 1):
            for fresh in range(1, total + 1):
                next_marker[total][fresh] += continuations[fresh + 1][fresh + 1]
        next_continuations = without_repeats(continuations, limit)
        for total in range(1, limit + 1):
            for fresh in range(1, total + 1):
                next_continuations[total][fresh] += next_marker[fresh][fresh]
        continuations, repeat_marker = next_continuations, next_marker
        counts.append(continuations[1][1])
    return counts


def right_counts(max_length):
    previous = [[]] + [[0] + [1] * total for total in range(1, max_length + 1)]
    counts = [1, 1]
    for limit in range(max_length - 1, 0, -1):
        row_sums = [sum(row) for row in previous]
        column_sums = [0] * (limit + 2)
        table = [[]]
        for total in range(1, limit + 1):
            for fresh in range(2, total + 1):
                column_sums[fresh] += previous[total + 1][fresh]
            table.append([0] + [row_sums[fresh + 1] + column_sums[fresh + 1]
                               for fresh in range(1, total + 1)])
        previous = table
        counts.append(previous[1][1])
    return counts


def prepend_counts(max_length):
    """Count the left class by introducing a new initial zero at each step."""
    states = {(0, 0): 1}
    counts = [1]
    for _ in range(max_length):
        children = Counter()
        for (initial, later), ways in states.items():
            children[initial + 1, later] += ways
            if later > 0:
                children[initial + 1, later - 1] += ways
            for j in range(1, initial + 1):
                children[j, initial + later - j] += ways
            for j in range(1, min(initial + 1, initial + later - 1) + 1):
                children[j, 0] += ways
        states = children
        counts.append(sum(states.values()))
    return counts


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("max_length", type=int, nargs="?", default=100)
    args = parser.parse_args()
    if args.max_length < 1:
        parser.error("max_length must be positive")
    left_compact = left_counts(args.max_length)
    right_compact = right_counts(args.max_length)
    prepend = prepend_counts(min(args.max_length, 40))
    assert prepend == left_compact[:len(prepend)]
    for length, (left_count, right_count) in enumerate(zip(left_compact, right_compact)):
        assert left_count == right_count, (length, left_count, right_count)
        if 1 <= length <= 17:
            assert left_count == left(length - 1, (), 1), length
            assert right_count == right(length - 1, 0, 2), length
        print(length, left_count)
    assert left(3, (), 2) == right(3, 0, 3) + 1
