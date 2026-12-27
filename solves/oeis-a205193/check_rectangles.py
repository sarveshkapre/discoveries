"""Two counts of Hardin rectangles. No external dependencies or downloaded tables needed."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys


def rises(a, b, c, d):
    return int(a < b) + (b < c) + (c < d) + (d < a)


def direct(k, height):
    """Row enumeration using only the original clockwise comparison rule."""
    rows = list(product(range(2), repeat=k + 1))
    nxt = {u: [] for u in rows}
    for u, v in product(rows, repeat=2):
        row = tuple(rises(u[j], u[j + 1], v[j + 1], v[j]) for j in range(k))
        if all(a != b for a, b in zip(row, row[1:])):
            nxt[u].append((v, row))
    states = Counter({(u, ()): 1 for u in rows})
    for _ in range(height):
        new = Counter()
        for (u, prev), count in states.items():
            for v, row in nxt[u]:
                if all(a != b for a, b in zip(row, prev)):
                    new[v, row] += count
        states = new
        yield sum(states.values())


@lru_cache(None)
def end_data(k, phase):
    """Signed start and terminal functional for the compressed states."""
    odd = k % 2
    w = k // 2 if odd else k - 1
    left = [0] * (w + 1)
    right = [0] * (w + 1)
    cap = w + 1 - phase if odd else w
    for a, b in product(range(w + 1), repeat=2):
        if a + b > cap or (not odd and ((a and a % 2 == 0) or b % 2)):
            continue
        if odd:
            weight = 2**(max(0, a - 1) + max(0, b - 1))
        else:
            weight = 2**(a // 2 + max(0, b // 2 - 1))
        left[a] += weight
        left[b] += weight
        left[0] -= weight
        for t in range(w + 1):
            if t + (a if odd or t % 2 else b) <= w:
                right[t] += weight
    return left, right


def step(k, vec):
    out = [0] * len(vec)
    for t, count in enumerate(vec):
        out[max(0, t - 1)] += count
        if k % 2:
            out[-1] += (1 + (t == 0)) * count
        elif t % 2 == 0:
            out[-1] += count
    return out


def table(n, k):
    """Exact count for all positive n,k, using the shorter dimension as width."""
    if n < k:
        n, k = k, n
    length = n + k - 1
    ans = 0
    for e in (0, 1):
        last = (length - 1 - e) % 2
        if k % 2:
            m = (length + 1 - e) // 2 - (k - 1)
            vec = end_data(k, e)[0]
            end = end_data(k, last)[1]
        else:
            m = n - k + 1
            vec, end = end_data(k, 0)
        assert m >= 0
        for _ in range(m):
            vec = step(k, vec)
        ans += 4 * sum(x*y for x, y in zip(vec, end))
    return ans


def compare_file(path):
    """The published offsets list the antidiagonals with n,k starting at one."""
    values = [line.split() for line in Path(path).read_text().splitlines()
              if line.strip() and not line.lstrip().startswith("#")]
    i = 0
    for diagonal in range(2, len(values) + 2):
        for n in range(1, diagonal):
            if i == len(values):
                break
            index, value = map(int, values[i])
            assert index == i + 1
            assert table(n, diagonal - n) == value, (index, n, diagonal - n)
            i += 1
        if i == len(values):
            break
    assert i >= 1300
    print(f"Matched {i} supplied values.")


def check():
    for k in range(1, 8):
        for n, count in enumerate(direct(k, 3*k + 2), 1):
            assert table(n, k) == count, (n, k, count, table(n, k))
    for k in range(1, 25):
        values = [None] + [table(n, k) for n in range(1, 4*k + 6)]
        first = max(3, 2*k) if k % 2 else 2*k - 1
        for n in range(first, len(values)):
            if k % 2:
                rhs = 2*values[n - 2] + values[n - k - 1]
            else:
                rhs = values[n - 1] + sum((-1)**j * values[n - j] for j in range(2, k + 1))
            assert values[n] == rhs, (n, k, values[n], rhs)
    print("Direct row checks through width 7 and recurrence checks through width 24 passed.")


if __name__ == "__main__":
    check()
    if len(sys.argv) == 2:
        compare_file(sys.argv[1])
