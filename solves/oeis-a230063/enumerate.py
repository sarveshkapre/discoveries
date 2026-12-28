"""Direct enumeration in row-major order. No compressed states."""

from itertools import product


def count(n: int) -> int:
    cells = range(3 * n)
    neighbours = [
        [j for j in cells if abs(i // 3 - j // 3) == abs(i % 3 - j % 3) == 1]
        for i in cells
    ]
    return sum(
        all(any(grid[i] + grid[j] == 2 for j in neighbours[i]) for i in cells)
        for grid in product(range(3), repeat=3 * n)
    )


if __name__ == "__main__":
    result = [count(n) for n in range(1, 5)]
    assert result == [0, 9, 45, 441]
    print(result)
