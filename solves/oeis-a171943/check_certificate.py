"""Regenerate the finite witness in A171943.lean and cross-check the published sample."""
from hashlib import sha256
from pathlib import Path

MODULUS = 23_284_800
TABLE = "47e975574c87ade02ba28e43216b89a455c51bba09637d7b558db2b66db592b1"


def tick(state, d):
    a, b = state
    return b % 10, b + a * d


def trace(start, d, width):
    """Find the first repetition of the two units digits in a fixed block."""
    seen = {}
    path = []
    a, b = start
    while (a, b % 10) not in seen:
        assert b < width
        if a == 0 and b % 10 == 0:
            return (len(path), 0, 0, 0), None
        seen[a, b % 10] = len(path)
        path.append((a, b))
        a, b = tick((a, b), d)
    pre = seen[a, b % 10]
    stride = b - path[pre][1]
    assert stride > 0 and stride % 10 == 0 and MODULUS % stride == 0
    # Take out complete cycles, retaining a crossing in the first copy.
    pad = (width - 1 - path[pre][1]) // stride * stride
    cut = width - pad
    t = path[pre]
    for tail in range(len(path) - pre):
        u = tick(t, d)
        if u[1] >= cut:
            return (pre, len(path) - pre, tail, cut), (u[0], u[1] - cut)
        t = u
    raise AssertionError("missing crossing")


def certificate():
    assert (10**52 - 10**10) % MODULUS == 0
    states = {(a, b) for a in range(10) for b in range(9)}
    layers = []
    d, width = 2, 10**10
    while states:
        assert len(layers) < 60
        following = set()
        layer = []
        for start in sorted(states):
            hint, dest = trace(start, d, width)
            layer.append("⟨" + str(start) + ", " + ", ".join(map(str, hint)) + "⟩")
            if dest is not None:
                following.add(dest)
        layers.append(layer)
        states = following
        d += 1
        if d == 10:
            d, width = 1, 10 * width
    assert len(layers) == 58 and sum(map(len, layers)) == 430
    return "  [" + ",\n   ".join("[" + ",\n    ".join(row) + "]" for row in layers) + "]"


def sample():
    terms = [1, 1]
    while len(terms) < 57_701:
        terms.append(terms[-1] + (terms[-2] % 10) * int(str(terms[-1])[0]))
    assert terms[-2:] == [500_000, 500_040]
    rows = "".join(f"{i} {x}\n" for i, x in enumerate(terms[:10_000], start=1))
    assert sha256(rows.encode("ascii")).hexdigest() == TABLE


if __name__ == "__main__":
    source = Path(__file__).with_name("A171943.lean").read_text(encoding="utf-8")
    data = source.split("private def witness : List (List Hint) :=\n", 1)[1].split("\n\n", 1)[0]
    assert data == certificate()
    sample()
    print("Matched 430 hints over 58 intervals and the 10,000 published terms.")
    print("The two initial ones give 500040 from index 57701.")
