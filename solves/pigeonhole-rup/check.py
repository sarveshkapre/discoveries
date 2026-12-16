"""Check the learned traces, input-resolution closure, and small partial assignments."""
import json
from itertools import combinations, permutations, product
from pathlib import Path

root = Path(__file__).resolve().parent


def clauses(rows, holes):
    seats = [frozenset(range(p * holes + 1, (p + 1) * holes + 1)) for p in range(rows)]
    collisions = [frozenset((-(p * holes + h), -(q * holes + h)))
                  for p, q in combinations(range(rows), 2) for h in range(1, holes + 1)]
    return seats + collisions


def rup(database, goal):
    assigned = {-v for v in goal}
    while True:
        before = len(assigned)
        for clause in database:
            if not clause.isdisjoint(assigned):
                continue
            free = [lit for lit in clause if -lit not in assigned]
            if not free:
                return True
            if len(free) == 1:
                assigned.add(free[0])
        if len(assigned) == before:
            return False


def powerset(items):
    seq = tuple(items)
    for size in range(len(seq) + 1):
        for subset in combinations(seq, size):
            yield frozenset(subset)


def orbit(clause, rows, holes):
    family = set()
    for row_order in permutations(range(rows)):
        for col_order in permutations(range(holes)):
            members = []
            for lit in clause:
                r, c = divmod(abs(lit) - 1, holes)
                variable = row_order[r] * holes + col_order[c] + 1
                members.append(variable if lit > 0 else -variable)
            family.add(frozenset(members))
    return family


def classify(rows, holes):
    database = clauses(rows, holes)
    examples = json.loads((root / f"first{rows}x{holes}.json").read_text())
    firsts = [database[0], database[rows]] + [frozenset(r["learned"]) for r in examples]
    known = set()
    for i, first in enumerate(firsts):
        assert rup(database, first)
        assert not any(rup(database, first - {lit}) for lit in first)
        family = orbit(first, rows, holes)
        assert family.isdisjoint(known)
        if i >= 2:
            assert len(family) == examples[i - 2]["orbit"]
        known.update(family)
    assert set(database) <= known
    cases = 0
    for first in firsts:
        for ax in database:
            for lit in first:
                if -lit not in ax:
                    continue
                child = (first - {lit}) | (ax - {-lit})
                if any(-x in child for x in child):
                    continue
                assert any(sub in known for sub in powerset(child)), (first, ax, lit)
                cases += 1
    print(f"PHP({rows},{holes}): {len(known)} minimal initial RUP clauses in {len(firsts)} orbits; {cases} non-tautological representative input resolutions checked.")
    return known


def small_stable_check(primes):
    # A database clause is stable if already true or if at least two literals remain open.
    base = clauses(4, 3)
    masks = [(sum(1 << (x - 1) for x in c if x > 0),
              sum(1 << (-x - 1) for x in c if x < 0)) for c in base]
    stable_count = 0
    non_rup = set()
    for vals in product((-1, 0, 1), repeat=12):
        pos = sum(1 << i for i, val in enumerate(vals) if val == 1)
        neg = sum(1 << i for i, val in enumerate(vals) if val == -1)
        unknown = ~(pos | neg)
        if any(not ((p & pos) | (n & neg)) and ((p | n) & unknown).bit_count() < 2
               for p, n in masks):
            continue
        stable_count += 1
        false_lits = [-(i + 1) * val for i, val in enumerate(vals) if val]
        non_rup.update(powerset(false_lits))
    assert stable_count == 304 and len(non_rup) == 736 and len(primes) == 214
    assert non_rup.isdisjoint(primes)
    print("All 531,441 ternary partial assignments checked: 304 stable, 736 distinct clauses falsified by a stable assignment, 950 candidates including the 214 primes.")


def trace(name):
    w = json.loads((root / name).read_text())
    base = clauses(w["pigeons"], w["holes"])
    for c in w["clauses"]:
        goal = frozenset(c)
        assert len(goal) == len(c) and all(0 < abs(x) <= w["pigeons"] * w["holes"] for x in c)
        assert all(-x not in goal for x in goal) and rup(base, goal), (name, c)
        base.append(goal)
    assert not w["clauses"][-1]
    print(f"{name}: {len(w['clauses'])} chronological learned clauses ending in empty.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for filename in ["five-4x3.json", "nineteen-5x4.json", "trace16.json",
                     "public15.json", "discussion15.json", "trace14.json"]:
        trace(filename)
    small = classify(4, 3)
    assert len(classify(5, 4)) == 4505
    small_stable_check(small)
