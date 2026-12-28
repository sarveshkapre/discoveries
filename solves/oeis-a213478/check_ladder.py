"""Compare the two Fibonacci laws with explicit walks, including their last row."""
from collections import Counter
from math import comb


def enumerate_paths(n):
    graph = {}
    for x in range(n):
        for y in (0, 1):
            neighbors = [(u, y) for u in (x - 1, x + 1) if 0 <= u < n]
            graph[x, y] = neighbors + [(x, 1 - y)]
    paths = Counter()

    def extend(start, v, used, turns):
        # A new vertex may meet the path only at its current tip.
        free = [w for w in graph[v] if w not in used and
                all(u == v or u not in used for u in graph[w])]
        if not free:
            paths[start, v, turns] += 1
        for w in free:
            used.add(w)
            extend(start, w, used, turns + (v[1] != w[1]))
            used.remove(w)

    for p in graph:
        extend(p, p, {p}, 0)
    return paths


def check(n, fib):
    paths = enumerate_paths(n)
    starts, ends, predicted = Counter(), Counter(), Counter()
    for (p, q, _), value in paths.items():
        starts[p] += value
        ends[q] += value
    for i in range(n):
        for row in (0, 1):
            total = 0
            for j in (0, n - 1):
                d = abs(j - i)
                if not d:
                    continue
                total += fib[d + 2]
                for p in range(1, d + 1):
                    ways = comb(d + 1 - p, p - 1) + comb(d - p, p - 1)
                    if ways:
                        predicted[(i, row), (j, row ^ (p % 2)), p] = ways
            assert starts[i, row] == total
            assert ends[i, row] == (fib[n + 3] - 3 if i in (0, n - 1) else 0)
    assert predicted == paths
    return [starts[i, 0] for i in range((n + 1) // 2)], [
        ends[i, 0] for i in range((n + 1) // 2)]


if __name__ == "__main__":
    fib = [0, 1]
    for _ in range(22):
        fib.append(fib[-1] + fib[-2])
    for n in range(2, 21):
        a, b = check(n, fib)
        print(n, a, b)
