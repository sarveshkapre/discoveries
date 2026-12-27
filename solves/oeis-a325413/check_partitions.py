"""Exhaust all partitions without using the proof's extremal bounds."""
from collections import Counter


def partitions(n, largest):
    if not n:
        yield ()
    for part in range(min(n, largest), 0, -1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


def lengths(parts):
    while parts:
        yield len(parts)
        if len(parts) == 1:
            break
        parts = tuple(Counter(parts).values())


def main():
    assert list(lengths((3, 2, 2, 1, 1))) == [5, 3, 2, 2, 1]
    initial = [0, 1, 3, 5, 8, 9, 10]
    maxima = []
    total = 0
    for n in range(36):
        scores = [sum(lengths(p)) for p in partitions(n, n)]
        total += len(scores)
        maxima.append(max(scores))
        expected = initial[n] if n < 7 else n + 5
        assert maxima[-1] == expected, (n, maxima[-1])
        if n >= 7:
            assert sum(lengths((3, 2) + (1,) * (n - 5))) == expected
    assert set(range(41)) - set(maxima) == {2, 4, 6, 7, 11}
    print(f"Checked {total} partitions for 0 <= n <= 35, including the empty partition.")


if __name__ == "__main__":
    main()
