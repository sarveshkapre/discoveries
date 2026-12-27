"""Enumerate subsets of the actual graph independently of the layer recurrence."""


def count(n: int) -> int:
    vertices = [(i, j) for i in range(n) for j in range(3)]
    closed = [
        sum(1 << k for k, (r, c) in enumerate(vertices)
            if i == r or (j == c and abs(i - r) == 1))
        for i, j in vertices
    ]
    return sum(all(subset & neighbours for neighbours in closed)
               for subset in range(1 << len(vertices)))


if __name__ == "__main__":
    counts = [count(n) for n in range(7)]
    assert counts == [1, 7, 51, 383, 2865, 21449, 160579]
    print(counts)
