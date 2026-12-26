"""Regression checks for the revised opening. Run from checks with assertions enabled."""
from itertools import product


def edges(order):
    return {frozenset(pair) for pair in zip(order, order[1:])}


def qualified(graph, group):
    return any(pair.issubset(group) for pair in graph)


def check_figures():
    label = edges("21634572")
    assert qualified(label, "27") and qualified(label, "57")
    assert not qualified(label, "137")
    ring = edges("BAFCDEGB")
    assert [i for i in "ABCDE" if not qualified(ring, i + "FG")] == ["D"]
    assert all(qualified(ring, pair) for pair in ["AB", "AF", "BG"])
    for order, endpoints in [("BAXCDY", "AC"), ("BAXDCY", "AD"), ("ABXCDY", "BC")]:
        graph = edges(order)
        assert {e for e in graph if e.issubset("ABCD")} == edges("AB") | edges("CD")
        assert not qualified(graph, endpoints)
        assert all(qualified(graph, "X" + i) for i in endpoints)
    last = edges("ABXCDY")
    assert not any(qualified(last, g) for g in ["AC", "AXD", "AXY"])
    assert all(qualified(last, g) for g in ["ACD", "ACX", "AXDC", "AXDY", "CD"])


def observations(m, u, w):
    return ((u + m) % 67, (w + u) % 67)


def check_pair():
    assert observations(29, 11, 17) == observations(10, 30, 65) == (40, 28)
    for m in range(67):
        for u, w in product(range(67), repeat=2):
            v, y = observations(m, u, w)
            assert (v - m) % 67 == u and (y - (v - m)) % 67 == w
            assert (v - (y - w)) % 67 == m
            assert (v - y) % 67 == (m - w) % 67


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check_figures()
    check_pair()
    print("Figures 1 to 3 and all 300,763 hidden value and pad combinations passed.")
