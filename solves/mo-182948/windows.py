"""Exact full-window probabilities. Standard library, Python 3.10 or newer."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial


def count(a, b, width):
    """Return the number of hits and the number of balanced words.

    Keep only histories with no hit so far. Sorting forgets names.
    Each tied choice must still contribute once per original letter.
    """
    if min(a, b, width) < 1:
        raise ValueError("positive integers required")
    size = factorial(a * b) // factorial(b) ** a
    if width > a * b or width < a:
        return 0, size
    layer = {((0, width),) * a: 1}
    for length in range(1, a * b + 1):
        following = defaultdict(int)
        for state, ways in layer.items():
            for i, (used, _) in enumerate(state):
                if used == b:
                    continue
                pairs = [(u, min(width, age + 1)) for u, age in state]
                pairs[i] = (used + 1, 0)
                if length >= width and all(age < width for _, age in pairs):
                    continue
                following[tuple(sorted(pairs))] += ways
        layer = following
    return size - sum(layer.values()), size


def direct(a, b):
    """Generate each distinct word once and inspect literal slices."""
    letters = list(range(a))
    word = []
    left = [b] * a
    counts = Counter()

    def visit():
        if len(word) == a * b:
            counts[0] += 1
            for w in (a, 2 * a):
                if any(len(set(word[i:i + w])) == a for i in range(len(word) - w + 1)):
                    counts[w] += 1
            return
        for x in letters:
            if left[x]:
                word.append(x)
                left[x] -= 1
                visit()
                left[x] += 1
                word.pop()

    visit()
    return counts


def check():
    pairs = [(a, b) for a in range(1, 7) for b in range(1, 11) if a * b <= 10]
    for a, b in pairs:
        ref = direct(a, b)
        for width in (a, 2 * a):
            assert count(a, b, width) == (ref[width], ref[0]), (a, b, width)
    print(f"Direct slice checks passed for {len(pairs)} pairs of parameters.")
    for a, b in [(2, 2), (3, 2), (3, 6), (4, 4), (3, 24)]:
        print(a, b, *(Fraction(*count(a, b, w)) for w in (a, 2 * a)))


if __name__ == "__main__":
    check()
