"""Complete induced paths on 3 by n grids, using column masks."""
from pathlib import Path
from functools import cache


def vert(a):
    return (a << 1 | a >> 1) & 7


def raw(is_end, s, t=0):
    """Mark t=0 (ordinary), 1 (side) or 2 (middle) as distinguished."""
    left, a, safe, need, sealed, other = s
    h = vert(a)
    for b in range(8):
        if b and (sealed or (a and not a & b)):
            continue
        if need & ~(a | h | b):
            continue
        ones = 0
        for y in [1, 2, 4]:
            if not a & y:
                continue
            degree = bool(left & y) + bool(b & y) + (vert(y) & a).bit_count()
            if degree == 1:
                ones |= y
            elif degree != 2:
                break
        else:
            if t & ~ones:
                continue
            rest = ones ^ t
            count = other + rest.bit_count()
            if count > 1:
                continue
            end = t if is_end else rest
            if end & ~safe:
                continue
            if any(not (z & (a | b | left)) and not (a & vert(z) & ~end)
                   for z in (1, 2, 4) if z & vert(end)):
                continue
            yield (a, b, left | a | h, end, sealed or bool(a and not b), count)


@cache
def step(*args):
    return tuple(raw(*args))


def render(s):
    return "⟨" + ", ".join(str(x).lower() for x in s) + "⟩"


def follow(by_end, states, mark=0):
    return {t for s in states for t in step(by_end, s, mark)}


def close(by_end, states):
    while True:
        more = follow(by_end, states) - states
        if not more:
            return sorted(states)
        states = states | more


def make_tables():
    yield "/- Finite certificates. Neither minimality nor reachability is required. -/"
    initial = {(0, a, 7, 0, False, 0) for a in range(8)}
    for by_end, name in [(False, "startTable"), (True, "endTable")]:
        before = initial
        roots = set()
        for i in range(7 if by_end else 2):
            roots.update(follow(by_end, before, 1))
            if i < 2:
                roots.update(follow(by_end, before, 2))
            before = follow(by_end, before)
        states = close(by_end, roots)
        rows = {s: [int(not s[1] and s[-1])] for s in states}
        for r in range(10):
            for s in states:
                rows[s].append(sum(rows[t][r] for t in step(by_end, s)))
        yield f"private def {name} : List (Cut × List ℤ) := ["
        yield ",\n".join(f"  ({render(s)}, {rows[s]})" for s in states) + "]\n"
    internal = close(True, follow(True, initial))
    yield "private def interior : List Cut := ["
    yield ",\n".join("  " + render(s) for s in internal) + "]"


if __name__ == "__main__":
    source = Path(__file__).with_name("A213954.lean").read_text(encoding="utf-8")
    assert "\n".join(make_tables()) in source
    print("All three generated tables match the Lean certificates.")
