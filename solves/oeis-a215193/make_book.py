"""Rebuild and compare the untrusted witness table used by A215193.lean.

Python 3.10+, standard library. A failed search would be inconclusive.
The Lean checker verifies each translation, empty leaf and branch on its own.
"""

from collections import Counter
from itertools import product
from pathlib import Path

ALL = (1 << 12) - 1
STEPS = (1, 1, 2, 2, 3, 3, 4)
ROWS = [
    tuple(int(i <= j < i+k) - int(i+k <= j < i+2*k) for j in range(6))
    for k in (1, 2, 3) for i in range(7 - 2*k)
]


def mask(flags):
    return sum(int(b) << i for i, b in enumerate(flags))


def bits(n):
    while n:
        yield n & -n
        n &= n - 1


def subsets(n):
    s = n
    while s:
        yield s
        s = (s - 1) & n
    yield 0


def equations(x):
    return mask(sum(a*b for a, b in zip(r, x)) == 0 for r in ROWS)


def support(d, x):
    return mask([t != 0 for t in x] + [t != d for t in x])


def candidates():
    """Group small directions by the equalities and boundary pins they satisfy."""
    examples = {}
    for d in range(1, 5):
        for x in product(range(d+1), repeat=6):
            examples.setdefault((equations(x), support(d, x)), (d, x))
    index = {}
    for (eq, supp), ray in examples.items():
        for q in subsets(eq):
            for f in subsets(ALL ^ supp):
                index.setdefault((q, f), {}).setdefault(supp, ray)
    return index


def shrink(index, q, f):
    """Try dropping requirements to reuse one obstruction at many leaves."""
    for bit in bits(q):
        if (q ^ bit, f) not in index:
            q ^= bit
    for bit in bits(f):
        if (q, f ^ bit) not in index:
            f ^= bit
    return q, f


def collect():
    index = candidates()
    todo = [(q, 0, STEPS) for q in range(512)]
    seen, empty, rays = set(), set(), set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        q, f, ds = state
        if (q, f) not in index:
            empty.add(shrink(index, q, f))
            continue
        # First usable step, then a sparse direction to limit branching.
        for step in ds:
            options = [(m.bit_count(), m, x)
                       for m, (d, x) in index[q, f].items() if step % d == 0]
            if options:
                _, supp, x = min(options)
                break
        else:
            raise ValueError(f"no direction at {state}")
        d = max(1, max(x))
        assert support(d, x) == supp and step % d == 0
        rays.add((d, x))
        k = ds.index(step)
        todo.extend((q, f | b, ds[:k] + ds[k+1:]) for b in bits(supp))
    return empty, rays


def wall(q, f):
    """Prove absence of a point at height one by integer separation."""
    if not q:
        assert f & (f >> 6)
        return (0,) * 9
    active = [i for i in range(9) if q >> i & 1]
    for bound in range(1, 5):
        signed = [j for i in range(1, bound+1) for j in (i, -i)]
        for w in product(signed, repeat=len(active)):
            if max(map(abs, w)) < bound:
                continue
            coeffs = [sum(c*ROWS[j][i] for j, c in zip(active, w)) for i in range(6)]
            minimum = 0
            for i, c in enumerate(coeffs):
                if f >> (i+6) & 1:
                    minimum += c
                elif not (f >> i & 1):
                    minimum += min(c, 0)
            if minimum > 0:
                weights = dict(zip(active, w))
                return tuple(weights.get(i, 0) for i in range(9))
    raise ValueError(f"no obstruction at {(q, f)}")


def entries():
    """Prefer moves over obstructions and small heights over large ones."""
    empty, rays = collect()
    result = []
    for q, f in sorted(empty):
        v = sum((c+4) << (4*i) for i, c in enumerate(wall(q, f)))
        result.append((q, f, 0, v))

    def key(ray):
        d, x = ray
        m = support(d, x)
        return d, m.bit_count(), m, x

    for d, x in sorted(rays, key=key, reverse=True):
        v = sum(a << (3*i) for i, a in enumerate(x))
        result.append((equations(x), ALL ^ support(d, x), d, v))
    return result[::-1]


def lookup_table(book):
    """For each of 21 bits give a mask of rows allowed at bit values 0 and 1."""
    def matches(row, j, want):
        q, f, d, _ = row
        have = (q + (f << 9)) >> j & 1
        # A direction must meet every requirement. A wall needs a subset.
        return have >= want if d else have <= want

    return [[mask(matches(row, j, b) for row in book) for b in (0, 1)]
            for j in range(21)]


def traverse(book, table):
    """Replay the actual lookup rule. It can reuse rows across distinct trees."""
    count = Counter()

    def visit(q, f, ds):
        possible = (1 << len(book)) - 1
        for j, choices in enumerate(table):
            possible &= choices[(q + (f << 9)) >> j & 1]
        assert possible
        rows, pins, d, _ = book[(possible & -possible).bit_length()-1]
        count[d] += 1
        if not d:
            assert rows & q == rows and pins & f == pins
            return
        assert rows & q == q and pins & f == f
        k = next(i for i, t in enumerate(ds) if t % d == 0)
        for b in bits(ALL ^ pins):
            visit(q, f | b, ds[:k] + ds[k+1:])

    for q in range(512):
        visit(q, 0, STEPS)
    return count


def render(book, table):
    residues = [(1 << i) % 1171 for i in range(len(book))]
    assert len(book) < 2**11 and len(set(residues)) == len(book)
    reverse_index = sum(i << (11*r) for i, r in enumerate(residues))
    packed = sum((d + (q << 3) + (f << 12) + (v << 24)) << (64*i)
                 for i, (q, f, d, v) in enumerate(book))
    text = f"""import FaceCertificate

/-!
# Direction and obstruction dictionary

Generated by `make_book.py`. Each row has a 64-bit slot. The masks implement
a search heuristic. Its output is checked by `proveTree`.
-/

namespace AdditiveSquares.Certificate

private def packed : ℕ := 0x{packed:x}

"""
    for name, indices in (("equations", range(9)), ("faces", range(9, 21))):
        text += f"private def {name} (x : ℕ) : ℕ :=\n  "
        text += " &&&\n  ".join(
            f"(if x.testBit {i} then 0x{table[j][1]:x} else 0x{table[j][0]:x})"
            for i, j in enumerate(indices)
        )
        text += "\n\n"
    return text + f"""/-- Isolate the least set bit. For this dictionary the remainders of the
one-bit masks modulo 1171 are distinct. The table maps them back to indices.
This is only a lookup optimization. The checker handles a bad index. -/
private def selectBit (x : ℕ) : ℕ :=
  let bit := x - (x &&& (x - 1))
  (0x{reverse_index:x} >>> (11 * (bit % 1171))) % 2048

def book : Book where
  size := {len(book)}
  entry i := (packed >>> (64*i)) % (2^64)
  lookup q f := selectBit (equations q &&& faces f)

def steps : List ℕ := {list(STEPS)}

end AdditiveSquares.Certificate
"""


def main():
    book = entries()
    table = lookup_table(book)
    count = traverse(book, table)
    print(f"{len(book)} rows, {sum(count.values())} nodes, {count[0]} empty leaves.")
    expected = Path(__file__).with_name("FaceTables.lean").read_bytes()
    assert render(book, table).encode() == expected
    print("FaceTables.lean reproduced byte for byte.")


if __name__ == "__main__":
    main()
