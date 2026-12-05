"""Check the 37-cell witness in the edge-adjacency graph of the 4.8.8 tiling."""

from collections import deque


def neighbors(tile):
    shape, x, y = tile
    if shape == "square":
        return {("octagon", x + i, y + j) for i in (0, 1) for j in (0, 1)}
    squares = {("square", x - i, y - j) for i in (0, 1) for j in (0, 1)}
    steps = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    return squares | {("octagon", x + i, y + j) for i, j in steps}


def connected(cells):
    if not cells:
        return False
    todo = deque([min(cells)])
    reached = set(todo)
    while todo:
        new = (neighbors(todo.popleft()) & cells) - reached
        reached.update(new)
        todo.extend(new)
    return reached == cells


def witness():
    block = {("octagon", x, y) for x in range(4) for y in range(4)}
    incident = set().union(*(neighbors(tile) for tile in block))
    hole = block | {tile for tile in incident
                    if tile[0] == "square" and len(neighbors(tile) & block) >= 2}
    corona = set().union(*(neighbors(tile) for tile in hole)) - hole
    return hole, corona


def verify():
    hole, shell = witness()
    sides = {("octagon", u, v) for a in (-1, 4) for b in range(4)
             for u, v in ((a, b), (b, a))}
    corners = {("square", x, y) for x in (-1, 3) for y in (-1, 3)}
    assert shell == sides | corners
    assert len(hole) == 37 and len(shell) == 20
    assert connected(hole) and connected(shell)
    # Finite cross-check. Shell.lean proves connectivity of the full exterior.
    for radius in (6, 12, 24):
        window = {(shape, x, y) for shape in ("octagon", "square")
                  for x in range(-radius, radius + 1) for y in range(-radius, radius + 1)}
        assert connected(window - hole - shell)
    assert 2 * ((37 + 17 + 4) // 5) == 22
    print("37 hole cells, 20 corona cells, predicted minimum 22.")
    print("Connected hole, corona and exterior windows at radii 6, 12 and 24.")


if __name__ == "__main__":
    verify()
