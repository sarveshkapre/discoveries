"""Check the two recovered Erdős #556 restricted instances using only Python."""
import json
from itertools import combinations
from pathlib import Path

RECOVERED = Path(__file__).resolve().parent.parent / "recovered"


def clauses(lines):
    result = []
    for line in lines:
        if line.startswith(("c", "p")) or not line.strip():
            continue
        literals = tuple(map(int, line.split()))
        assert literals[-1] == 0 and 0 not in literals[:-1]
        result.append(literals[:-1])
    return result


def conflict(formula, assumptions):
    true = set(assumptions)
    while not any(-literal in true for literal in true):
        size = len(true)
        for clause in formula:
            if any(literal in true for literal in clause):
                continue
            pending = [literal for literal in clause if -literal not in true]
            if not pending:
                return True
            if len(pending) == 1:
                true.add(pending[0])
        if len(true) == size:
            return False
    return True


def check_rup(formula, proof):
    formula = list(formula)
    for clause in proof:
        assert conflict(formula, [-lit for lit in clause]), clause
        formula.append(clause)
    assert proof and not proof[-1]
    return len(proof)


def check_assignments(formula, slots):
    required = []
    for slot in range(slots):
        assignment = tuple(3 * slot + c for c in (1, 2, 3))
        required.append(assignment)
        required.extend((-a, -b) for a, b in combinations(assignment, 2))
    assert formula[:len(required)] == required
    return formula[len(required):]


def path_exists(adjacency, start, end, length):
    def search(vertex, visited, remaining):
        if remaining == 1:
            return end in adjacency[vertex]
        candidates = adjacency[vertex] - visited - {end}
        return any(search(nxt, visited | {nxt}, remaining - 1) for nxt in candidates)
    return search(start, {start}, length)


def has_odd_cycle_barrier(adjacency, small_components_allowed):
    color = {}
    for root in range(len(adjacency)):
        if root in color:
            continue
        color[root] = 0
        component = [root]
        bipartite = True
        for u in component:
            for v in adjacency[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    component.append(v)
                elif color[u] == color[v]:
                    bipartite = False
        if not bipartite and not (small_components_allowed and len(component) < 9):
            return False
    return True


def check_extension(formula):
    data = json.loads((RECOVERED / "odd_n9_K32.json").read_text())
    assert data["order"] == 32 and data["n"] == 9
    adjacency = [[set() for _ in range(32)] for _ in range(3)]
    edges = set()
    for u, v, color in data["edges"]:
        assert 0 <= u < v < 32 and 0 <= color < 3 and (u, v) not in edges
        edges.add((u, v))
        adjacency[color][u].add(v)
        adjacency[color][v].add(u)
    assert edges == set(combinations(range(32), 2))
    assert all(has_odd_cycle_barrier(graph, True) for graph in adjacency)
    for clause in formula:
        assert len(clause) == 2 and all(lit < 0 for lit in clause)
        (u, a), (v, b) = (divmod(-lit - 1, 3) for lit in clause)
        assert a == b and u != v and path_exists(adjacency[a], u, v, 7), clause


def check_cyclic(formula):
    checked_distances = set()
    for clause in formula:
        assert len(clause) >= 1 and all(lit < 0 for lit in clause)
        data = [divmod(-lit - 1, 3) for lit in clause]
        assert len({color for _, color in data}) == 1
        distances = tuple(sorted({d + 1 for d, _ in data}))
        assert distances[0] >= 1 and distances[-1] <= 16
        if distances not in checked_distances:
            adjacency = [
                {(u + sign * d) % 33 for d in distances for sign in (-1, 1)}
                for u in range(33)
            ]
            assert path_exists(adjacency, 0, 0, 9), distances
            checked_distances.add(distances)
    return len(checked_distances)


def remove_cyclic_symmetry(formula, slots):
    # Rename colors in order of first occurrence along the distance slots.
    symmetry = [(1,)]
    symmetry.extend(
        (-3 * slot - 3, *(3 * prior + 2 for prior in range(slot)))
        for slot in range(1, slots)
    )
    assert formula[:len(symmetry)] == symmetry
    return formula[len(symmetry):]


def main():
    cyclic = "cyclic_K33_C9"
    extension = "standard_K32_plus_vertex_C9"
    for name, slots in ((cyclic, 16), (extension, 32)):
        cnf_lines = (RECOVERED / f"{name}.cnf").read_text().splitlines()
        header = cnf_lines[0].split()
        assert header[:2] == ["p", "cnf"] and int(header[2]) == 3 * slots
        formula = clauses(cnf_lines)
        assert int(header[3]) == len(formula)
        assert all(1 <= abs(lit) <= 3 * slots for clause in formula for lit in clause)
        witnesses = check_assignments(formula, slots)
        if name == cyclic:
            witnesses = remove_cyclic_symmetry(witnesses, slots)
            print(f"{name}: {check_cyclic(witnesses)} distance support sets produce a 9-cycle")
        else:
            check_extension(witnesses)
        proof = clauses((RECOVERED / f"{name}.drup").read_text().splitlines())
        steps = check_rup(formula, proof)
        print(f"{name}: {len(witnesses)} cycle clauses justified, {steps} RUP additions checked")


if __name__ == "__main__":
    main()
