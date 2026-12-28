"""Check the claimed series against an unbounded breadth-first search."""

from collections import deque
from itertools import accumulate


def distances(points):
    moves = [(i, j) for i in range(-2, 3) for j in range(-2, 3)
             if {abs(i), abs(j)} == {1, 2}]
    queue = deque([(0, 0)])
    distance = {(0, 0): 0}
    missing = set(points)
    missing.discard((0, 0))
    while missing:
        x, y = queue.popleft()
        for i, j in moves:
            q = (x + i, y + j)
            if q not in distance:
                distance[q] = distance[x, y] + 1
                queue.append(q)
                missing.discard(q)
    return distance


def backward(seq, k):
    return [v - (seq[i - k] if i >= k else 0) for i, v in enumerate(seq)]


def main(limit=120):
    axis = range(-limit, limit + 1)
    points = [(x, y) for x in axis for y in axis]
    lookup = distances(points)
    edge = [0] * (limit + 1)
    for x, y in points:
        edge[max(abs(x), abs(y))] += lookup[x, y]
    total = list(accumulate(edge))
    assert total[:5] == [0, 20, 52, 112, 200]
    numerator = [0, 20, 32, 20, 4, 8, 20, 16, -8, -8]
    for coefficients in [edge, backward(total, 1)]:
        for step in [2, 2, 3]:
            coefficients = backward(coefficients, step)
        assert coefficients == numerator + [0] * (limit + 1 - len(numerator))
    print(f"Verified both series for n = 0 through {limit} on {len(points)} points.")


if __name__ == "__main__":
    main()
