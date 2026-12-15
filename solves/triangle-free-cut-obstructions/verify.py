"""Compare the independent census to the two archived July summaries."""
import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def archived_graph(code):
    order = ord(code[0]) - 63
    bits = "".join(f"{ord(char) - 63:06b}" for char in code[1:])
    assert len(bits) >= order * (order - 1) // 2
    neighbors = [set() for _ in range(order)]
    position = 0
    for right in range(order):
        for left in range(right):
            if bits[position] == "1":
                neighbors[left].add(right)
                neighbors[right].add(left)
            position += 1
    return neighbors


def check_extremizer(example):
    graph = archived_graph(example["graph6"])
    classes = {frozenset(row) for row in graph}
    assert len(graph) == 10 and len(classes) == 5
    assert all(sum(row == group for row in graph) == 2 for group in classes)
    # Equal open neighborhoods give independent pairs and complete joins between pairs.
    adjacent = {group: {frozenset(graph[v]) for v in group} for group in classes}
    assert all(len(others) == 2 and group not in others for group, others in adjacent.items())
    # A simple 2-regular graph on five vertices must be one cycle.
    edges = [(u, v) for u, row in enumerate(graph) for v in row if u < v]
    assert min(sum(((mask >> u) & 1) == ((mask >> v) & 1) for u, v in edges)
               for mask in range(1 << 9)) == example["beta"] == 4


def main():
    hist = {}
    with (ROOT / "census.tsv").open() as stream:
        for family, order, colors, defect, count in csv.reader(stream, delimiter="\t"):
            key = (family, int(order), int(colors), int(defect))
            assert key not in hist and int(count) > 0
            hist[key] = int(count)

    for family, file in [("all", "atlas_summary.json"),
                         ("triangle-free", "trianglefree_connected_n_le_10_summary.json")]:
        archive = json.loads((ROOT / file).read_text())
        sizes, chromatic = Counter(), Counter()
        for (name, order, colors, defect), count in hist.items():
            if name == family:
                sizes[str(order)] += count
                chromatic[str(colors)] += count
        assert dict(sizes) == archive["counts_by_n"]
        assert dict(chromatic) == archive["counts_by_chromatic"]
        assert sum(sizes.values()) == archive["count"]
        print(f"{family}: {archive['count']} graphs; all order and chromatic totals match.")

    finite = {(n, c, b): k for (name, n, c, b), k in hist.items() if name == "triangle-free"}
    assert max(b for _, _, b in finite) == 4
    assert sum(k for (_, _, b), k in finite.items() if b == 4) == 1
    assert finite[(10, 3, 4)] == 1
    example = json.loads((ROOT / "trianglefree_connected_n_le_10_summary.json").read_text())
    check_extremizer(example["extrema"]["global_maxbeta"])
    print("Unique maximal defect: 4, on the five-cycle with each vertex doubled.")


if __name__ == "__main__":
    main()
