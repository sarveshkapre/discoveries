"""Check short strips on the original lattice and optionally all 300 OEIS values."""
from functools import lru_cache
from pathlib import Path
import sys


def brute_force(n):
    # Generate the bounded square lattice in (x,y), without a strip transfer.
    vertices = {(x, y) for x in range(n + 2) for y in range(n + 2)
                if 1 <= x + y <= 2 * n and abs(x - y) <= 2}
    graph = {v: [] for v in vertices}
    edge_count = 0
    for x, y in sorted(vertices):
        for v in ((x + 1, y), (x, y + 1)):
            if v in graph:
                bit = 1 << edge_count
                graph[x, y].append((v, bit))
                graph[v].append(((x, y), bit))
                edge_count += 1
    ends = sorted(v for v in vertices if len(graph[v]) % 2)
    assert ends == [(n - 1, n + 1), (n + 1, n - 1)]
    assert edge_count == 8 * n - 4

    @lru_cache(None)
    def search(vertex, unused):
        if vertex == ends[1]:
            return int(unused == 0)
        return sum(search(w, unused ^ bit) for w, bit in graph[vertex] if unused & bit)

    answer = search(ends[0], (1 << edge_count) - 1)
    search.cache_clear()
    return answer


def terms(limit):
    a, b = 1, 16
    for n in range(1, limit + 1):
        yield n, a
        a, b = b, 20 * b - 16 * a


if __name__ == "__main__":
    for n, value in terms(6):
        count = brute_force(n)
        assert value == count, (n, count, value)
        print(n, count)
    if len(sys.argv) > 1:
        rows = Path(sys.argv[1]).read_text().splitlines()
        data = [tuple(map(int, row.split())) for row in rows
                if row.strip() and not row.startswith("#")]
        assert data == list(terms(300))
        print("Matched all 300 OEIS values.")
