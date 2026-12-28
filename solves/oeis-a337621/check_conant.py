"""Rebuild the A337621 certificate. No third-party dependencies."""
from functools import cache
from pathlib import Path
import sys

# A term (z,i,j,r,s) means X^i Y^j z / ((1+X)^r (1+Y)^s).
# The two expansions below, in order, multiply squared series.
EXPAND = {
    'v': [('v', 0, 0, 0, -1), ('h', 1, 0, 0, 1)],
    'h': [('h', 0, 0, -1, 0), ('v', 0, 1, 1, 0), ('h', 1, 1, 1, 2)],
}


def section(term, x, y):
    """Extract exponents of parity (x,y), then halve them."""
    z, i, j, r, s = term
    row = set()
    for h, a, b, c, d in EXPAND[z]:
        m, n = r + c, s + d
        # Make denominators squares. An odd exponent produces two terms.
        for u in range(1 + m % 2):
            for v in range(1 + n % 2):
                p, q = i + a + u, j + b + v
                if p % 2 == x and q % 2 == y:
                    row ^= {(h, p // 2, q // 2, (m + 1) // 2, (n + 1) // 2)}
    return row


def close_terms():
    terms = [('v', 0, 0, 0, 0), ('h', 0, 0, 0, 0)]
    masks = []
    for term in terms:  # Growing queue, in discovery order.
        row = []
        for t in range(4):
            items = section(term, t % 2, t // 2)
            terms.extend(i for i in sorted(items) if i not in terms)
            row.append(sum(1 << terms.index(i) for i in items))
        masks.append(row)
    origin = sum(1 << i for i, (_, x, y, _, _) in enumerate(terms) if x == y == 0)
    return origin, masks


def machine():
    origin, masks = close_terms()
    states = [origin]
    moves = []
    for a in states:
        row = []
        for t in range(4):
            b = sum(((a & m[t]).bit_count() % 2) << i for i, m in enumerate(masks))
            if b not in states:
                states.append(b)
            row.append(states.index(b))
        moves.append(row)
    assert len(masks) == 12 and len(states) == 81
    return [s & 3 for s in states], moves


def patches(out, move):
    shapes = [(0, move[0][1], move[0][2], True, True)]
    links = []
    for a, e, n, left, bottom in shapes:
        if not (out[e] or out[n]):
            assert not out[move[a][3]]
        children = []
        for t in range(4):
            east = move[e if t % 2 else a][t ^ 1]
            north = move[n if t // 2 else a][t ^ 2]
            child = (move[a][t], east, north, left and t % 2 == 0, bottom and t // 2 == 0)
            if child not in shapes:
                shapes.append(child)
            children.append(shapes.index(child))
        links.append(children)
    assert len(shapes) == 517 and len({p[:3] for p in shapes}) == 504
    return shapes, links


def pack(name, values, width):
    assert max(values) < 2**width
    k = sum(v << (width * i) for i, v in enumerate(values))
    parts = []
    while k:
        parts.append(f"0x{k % 2**320:080x}")
        k >>= 320
    return f"private def {name} : ℕ := joinWords [\n  " + ",\n  ".join(reversed(parts)) + "]\n"


def certificate(out, move):
    shapes, links = patches(out, move)
    text = pack("outputs", out, 2)
    text += pack("transitions", [x for row in move for x in row], 7)
    for i, name in enumerate(["centers", "east", "north", "leftAxis", "bottomAxis"]):
        text += pack(name, [int(row[i]) for row in shapes], 7 if i < 3 else 1)
    for i in range(4):
        text += pack("link" + str(i), [row[i] for row in links], 10)
    return text


def diagonal_counts(limit, out, move):
    """Independent edge propagation using Sigrist's age ordering."""
    @cache
    def at(x, y):
        if x == y == 0:
            return 0
        return move[at(x // 2, y // 2)][x % 2 + 2 * (y % 2)]

    heights = [0] + [2 * (x & -x).bit_length() for x in range(1, limit)]
    vertical = [0] * limit
    horizontal = [0] * limit
    terms = [0]
    for n in range(1, limit):
        longest = run = 0
        # Descending x preserves both incoming edges on the previous diagonal.
        vertical[n], horizontal[n] = heights[n] + 1, 1
        for x in range(n - 1, 0, -1):
            y = n - x
            v, h = vertical[x], horizontal[x - 1]
            if v > h:
                horizontal[x] = heights[y] if not h and heights[y] < v else 0
            elif h > v:
                horizontal[x] = h
                vertical[x] = heights[x] + 1 if not v and heights[x] + 1 < h else 0
            else:
                assert not h and not v
                horizontal[x] = 0
            run = run + 1 if not (v or h) else 0
            if run > longest:
                longest = run
        vertical[0], horizontal[0] = 1, heights[n]
        if n < 512:
            for x in range(n + 1):
                assert out[at(x, n - x)] == bool(vertical[x]) + 2 * bool(horizontal[x])
        terms.append(longest)
    return terms


if __name__ == "__main__":
    out, move = machine()
    src = Path(__file__).with_name("A337621.lean").read_text()
    assert certificate(out, move) == src.split("-- BEGIN TABLES\n")[1].split("-- END TABLES")[0]
    print("Rebuilt all 81 states and 517 flagged patches")
    values = diagonal_counts(8192, out, move)
    assert values[:17] == [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 2, 1, 1]
    assert {values[2*i] - 2*values[i] for i in range(4096)} == {-1, 0, 1}
    print("Both edges agree on diagonals 0..511. All doubling tests passed through n = 4095")
    if len(sys.argv) == 2:
        rows = [tuple(map(int, s.split())) for s in Path(sys.argv[1]).read_text().splitlines()
                if s.strip() and not s.lstrip().startswith('#')]
        assert list(enumerate(values)) == rows
        print("Matched all 8192 published terms")
