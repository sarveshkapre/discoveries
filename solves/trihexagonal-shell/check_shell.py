"""Check the Lean witness and finite members of the radius construction."""

import re
from collections import deque
from pathlib import Path


def radius(x, y):
    return max(abs(x), abs(y), abs(x - y))


def hex_ball(r):
    return {("hexagon", x, y)
            for x in range(-r, r + 1) for y in range(-r, r + 1)
            if radius(x, y) <= r}


def neighbors(tile):
    kind, x, y = tile
    if kind == "up":
        return {("hexagon", x, y), ("hexagon", x + 1, y), ("hexagon", x + 1, y + 1)}
    if kind == "down":
        return {("hexagon", x, y), ("hexagon", x, y + 1), ("hexagon", x + 1, y + 1)}
    assert kind == "hexagon"
    return {("up", x, y), ("up", x - 1, y), ("up", x - 1, y - 1),
            ("down", x, y), ("down", x, y - 1), ("down", x - 1, y - 1)}


def boundary(tiles):
    return set().union(*(neighbors(tile) for tile in tiles)) - tiles


def connected(tiles):
    start = next(iter(tiles))
    seen = {start}
    queue = deque([start])
    while queue:
        for neighbor in (neighbors(queue.popleft()) & tiles) - seen:
            seen.add(neighbor)
            queue.append(neighbor)
    return seen == tiles


def lean_witness():
    source = Path(__file__).with_name("Shell.lean").read_text()
    sets = []
    for name in ("hole", "shell"):
        block = source.split(f"private def {name} : Finset Tile :=", 1)[1].split("\n\n", 1)[0]
        tiles = set()
        groups = re.findall(r"cells (hexagon|up|down) \[([^\]]+)\]", block)
        assert len(groups) == 3
        for kind, coordinates in groups:
            pairs = re.findall(r"\((-?\d+),\s*(-?\d+)\)", coordinates)
            assert len(pairs) == coordinates.count("(")
            tiles.update((kind, int(x), int(y)) for x, y in pairs)
        sets.append(tiles)
    return sets


def check(r, witness):
    core = hex_ball(r)
    hole = core | boundary(core)
    ring = hex_ball(r + 1) - core
    assert boundary(hole) == ring
    bridges = {t for t in boundary(ring) - hole if len(neighbors(t) & ring) == 2}
    assert len(bridges) == len(ring) == 6 * (r + 1)
    if r == 1:
        actual_hole, actual_shell = witness
        assert hole == actual_hole and ring <= actual_shell
        missing = bridges - actual_shell
        assert len(missing) == 1
        omitted = missing.pop()
    else:
        omitted = min(bridges)
    shell = ring | (bridges - {omitted})
    if r == 1:
        assert shell == actual_shell
    assert hole.isdisjoint(shell) and boundary(hole) <= shell
    assert connected(hole) and connected(shell)

    # Test a larger finite patch of the exterior. The unbounded exterior is
    # covered by the argument in the paper (and by Lean at radius one).
    outer = hex_ball(r + 3)
    exterior_patch = (outer | boundary(outer)) - (hole | shell)
    assert connected(exterior_patch)
    assert len(hole) == 9 * r * r + 15 * r + 7 and len(shell) == 12 * r + 11
    proposed = (len(shell) ** 2 + 6) // 18
    assert proposed < len(hole)
    print(f"r={r:2d}: hole={len(hole):4d}  shell={len(shell):3d}  proposed maximum={proposed}")


if __name__ == "__main__":
    witness = lean_witness()
    for radius_to_check in range(1, 13):
        check(radius_to_check, witness)
