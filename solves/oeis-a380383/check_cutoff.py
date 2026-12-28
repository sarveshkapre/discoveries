"""Reconstruct the finite certificate and check it against a direct fixed-k search."""
from math import isqrt
from pathlib import Path


def certificate():
    s = 343
    while s < 131072:
        options = []
        for v in range(1, isqrt(s) + 1):
            u0 = (s + 2*v) // (4*v - 1)
            for u in (u0, u0 + 1):
                c = 4*u*v - u - 2*v
                if u < 1 or c < 0 or c >= s + u or s > c + u:
                    continue
                cost = u*v + max(0, s - c)
                if max(0, 4*cost - s - 1)**2 < 4*s:
                    options.append((c, u, v))
        c, u, v = max(options)
        yield s, max(s, c), u, v
        s = max(s, c) + 1


def render(rows):
    pairs = [f"({u}, {v})" for _, _, u, v in rows]
    return "[\n" + ",\n".join("    " + ", ".join(pairs[i:i+7])
                            for i in range(0, len(pairs), 7)) + "]"


def fixed(n, k):
    """The fixed-k rule given by von Brömssen in A380378."""
    d, r = divmod(n, k)
    draw = (k % 2 == 0 and (d % 2 == 0 or r > 0))
    wins = k // 2 + 1 - int(draw)
    return (wins * (d // 2 + 1) + (d % 2) * max(0, wins - k + r)
            + int(draw) * ((d + 1) // 2))


if __name__ == "__main__":
    rows = list(certificate())
    assert render(rows) in Path(__file__).with_name("A380383.lean").read_text()
    print(f"{len(rows)} intervals cover 343 through {rows[-1][1]}.")
    last = None
    for n in range(2, 1501):
        costs = [fixed(n, k) for k in range(1, n + 1)]
        if n == 342:
            assert min(costs) == costs[35] == 95
        if min(costs) == min(costs[1::2]):
            last = n
    assert last == 342
    print("Direct fixed-k comparison through 1500 agrees.")
