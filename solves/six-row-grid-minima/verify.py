"""Check the width-six certificate without importing its search code."""

import json
from collections import Counter
from pathlib import Path


WIDTH = 6
ALL = (1 << WIDTH) - 1
ROWS = range(WIDTH)


def freeze(frontier):
    return frontier if isinstance(frontier, str) else tuple(tuple(pair) for pair in frontier)


def next_frontier(previous, present, vertical):
    """Return the outgoing pairs, a finished cycle, or an invalid column."""
    vertices = {row for row in ROWS if present >> row & 1}
    incoming = {row for pair in previous for row in pair}
    if not incoming <= vertices:
        return None
    incidents = {row: set() for row in vertices}
    for a, b in previous:
        incidents[a].add(b)
        incidents[b].add(a)
    required = {row: 2 - int(row in incoming) for row in vertices}
    for a in range(WIDTH - 1):
        if vertical >> a & 1:
            b = a + 1
            if a not in vertices or b not in vertices:
                return None
            required[a] -= 1
            required[b] -= 1
            incidents[a].add(b)
            incidents[b].add(a)
    if any(degree not in (0, 1) for degree in required.values()):
        return None
    groups = []
    unvisited = set(vertices)
    while unvisited:
        new = [min(unvisited)]
        unvisited.remove(new[0])
        endpoints = []
        while new:
            row = new.pop()
            if required[row]:
                endpoints.append(row)
            for nbr in incidents[row] & unvisited:
                unvisited.remove(nbr)
                new.append(nbr)
        groups.append(tuple(sorted(endpoints)))
    if len(groups) == 1 and groups[0] == ():
        return "closed"
    if all(len(group) == 2 for group in groups):
        return tuple(sorted(groups))
    return None


def all_transfers(frontiers):
    index = {frontier: i for i, frontier in enumerate(frontiers)}
    rows = []
    for present in range(ALL + 1):
        table = []
        for frontier in frontiers:
            if not present:
                out = {index[frontier]: 1} if frontier in ((), "closed") else {}
            elif frontier == "closed":
                out = {}
            else:
                out = Counter()
                for vertical in range(1 << (WIDTH - 1)):
                    target = next_frontier(frontier, present, vertical)
                    if target is not None:
                        out[index[target]] += 1
            table.append(out)
        rows.append(table)
    return rows


def m_step(state, rows):
    once, twice = state
    counts = Counter()
    for i, row in enumerate(rows):
        coefficient = (once >> i & 1) + 2 * (twice >> i & 1)
        if coefficient:
            for j, value in row.items():
                counts[j] += coefficient * value
    unique = sum(1 << j for j, value in counts.items() if value == 1)
    repeated = sum(1 << j for j, value in counts.items() if value >= 2)
    return (unique, repeated) if unique else None


def cost(word):
    return sum(WIDTH - mask.bit_count() for mask in word)


def check(data):
    frontiers = [freeze(row) for row in data["frontiers"]]
    assert frontiers[:2] == [(), "closed"]
    assert len(set(frontiers)) == len(frontiers)
    states = [tuple(entry) for entry in data["states"]]
    assert len(set(states)) == len(states) and states[0] == (1, 0)
    assert all(once and not once & twice for once, twice in states)
    rows = all_transfers(frontiers)
    provided_tiles = data["tiles"]
    assert len(provided_tiles) == ALL + 1
    for supplied, computed in zip(provided_tiles, rows):
        assert len(supplied) == len(frontiers)
        for expected, counts in zip(supplied, computed):
            assert expected == [sum(1 << j for j, value in counts.items() if value == 1),
                                sum(1 << j for j, value in counts.items() if value >= 2)]
    targets = data["next"]
    assert len(targets) == len(states)
    index = {state: i for i, state in enumerate(states)}
    for state, table in zip(states, targets):
        assert len(table) == ALL + 1
        for mask, provided in enumerate(table):
            computed = m_step(state, rows[mask])
            assert (None if computed is None else index[computed]) == provided

    def run(state, columns):
        for mask in columns:
            assert state is not None
            state = targets[state][mask]
        return state

    def accepted(state):
        return state is not None and bool(states[state][0] & 2)

    labels = data["earlyLabels"]
    small = [None, 0, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 8]
    assert data["early"] == small
    assert len(labels) == 17 and labels[0][0] == 0
    assert all(len(layer) == len(states) for layer in labels)
    for n in range(16):
        for state, old in enumerate(labels[n]):
            if old is not None:
                for mask, other in enumerate(targets[state]):
                    if other is not None:
                        new = labels[n + 1][other]
                        assert new is not None and new <= old + cost([mask])
        lower = small[n]
        for state, bound in enumerate(labels[n + 1]):
            if accepted(state) and bound is not None:
                assert lower is not None and lower <= bound
        word = data["earlyUpper"][n]
        if lower is not None:
            assert len(word) == n + 1 and cost(word) == lower and accepted(run(0, word))

    potential = data["potential"]
    for state, label in enumerate(labels[16]):
        if label is not None:
            assert potential[state][1] <= 5 * label - 32
    for state, phases in enumerate(potential):
        assert len(phases) == 5
        for phase, before in enumerate(phases):
            if accepted(state):
                assert before >= 10 - 2 * phase
            for mask, other in enumerate(targets[state]):
                if other is not None:
                    assert potential[other][(phase + 1) % 5] <= before + 5 * cost([mask]) - 2

    assert [row[0] for row in data["upper"]] == list(range(16, 26))
    for length, cut, word, pump in data["upper"]:
        assert len(word) == length and 0 <= cut <= length
        assert len(pump) == 10 and cost(pump) == 4 and cost(word) == 2 * (length // 5) + 2
        state = run(0, word[:cut])
        assert state is not None and run(state, pump) == state
        assert accepted(run(state, word[cut:]))

    print(f"Checked {len(states)} deterministic states and {len(states) * (ALL + 1)} masked transitions.")
    print("Checked exact minima through length 16, the five-phase lower potential, and ten pumpable upper words.")


if __name__ == "__main__":
    check(json.loads(Path(__file__).with_name("certificate.json").read_text()))
