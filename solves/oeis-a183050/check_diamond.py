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


def main(limit=150):
    axis = range(-limit, limit + 1)
    points = [(x, y) for x in axis for y in axis if abs(x) + abs(y) <= limit]
    lookup = distances(points)
    edge = [0] * (limit + 1)
    diag = [0] * (limit + 1)
    for x, y in points:
        edge[abs(x) + abs(y)] += lookup[x, y]
        if x > 0 and y >= 0:
            diag[x + y] += lookup[x, y]
    total = list(accumulate(edge))
    assert diag[:6] == [0, 3, 4, 5, 10, 15]
    assert edge == [4 * a for a in diag]
    numerator = [0, 3, 1, 4, 0, 4, 0, 1, 1, -2, 4, -2, 2, -2]
    for coefficients, factor in [(diag, 1), (edge, 4), (backward(total, 1), 4)]:
        for k in [3, 3, 1]:
            coefficients = backward(coefficients, k)
        cleared = [v + (coefficients[i - 2] if i >= 2 else 0)
                   for i, v in enumerate(coefficients)]
        assert cleared[:len(numerator)] == [factor * v for v in numerator]
        assert not any(cleared[len(numerator):])
    print(f"Verified three series through radius {limit} on {len(points)} points.")


if __name__ == "__main__":
    main()
