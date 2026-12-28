"""Check the distance law by BFS, optionally also compare an OEIS b-file."""
from pathlib import Path
import sys


def neighbors(t, x, y):
    """List all neighbors directly, including backward seam edges."""
    yield t, x + 1, y
    if y + 1 < x:
        yield t, x - 1, y
        yield t, x, y + 1
    if y:
        yield t, x, y - 1
    elif x == 1:
        yield (t - 1) % 12, 1, 0
    elif x % 2:
        for u in (x // 2, x // 2 + 1):
            yield (t - 1) % 12, u, u - 1
    if x == y + 1:
        for u in (2 * x - 1, 2 * x + 1):
            yield (t + 1) % 12, u, 0


def rank(t, x, y):
    s = (x + 1).bit_length() - 1
    return x - s + (t - s) % 2 + y


def expected(radius):
    yield 1
    yield 6
    v = 1
    for _ in range(2, radius + 1):
        if v > 1 and (v & (v - 1)) == 0:
            v += 1
        yield 6 * v
        v += 1


def check(radius):
    counts = list(expected(radius))
    seen = set()
    frontier = {(t, 1, 0) for t in range(1, 12, 2)}
    for n in range(2, radius + 1):
        assert len(frontier) == counts[n], n
        assert all(rank(*p) == n - 2 for p in frontier), n
        seen.update(frontier)
        frontier = {q for p in frontier for q in neighbors(*p)} - seen
    print(f"Matched {len(seen)} vertices at radii 2 through {radius}.")


if __name__ == "__main__":
    check(200)
    if len(sys.argv) > 1:
        lines = Path(sys.argv[1]).read_text().splitlines()
        data = [tuple(map(int, line.split())) for line in lines
                if line.strip() and not line.startswith("#")]
        assert data == list(enumerate(expected(2500)))
        print("Matched all 2501 published terms.")
