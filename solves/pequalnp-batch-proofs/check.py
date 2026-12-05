"""Replay three finite calculations from the publicly archived Lean inputs."""
import ast
import hashlib
import json
import re
from collections import Counter
from itertools import product
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
REPOSITORY = PACKAGE.parents[1]


def lean_list(text, name):
    match = re.search(r'let ' + name + r'\s*:[^;]*? := (\[[^;]+?\]);', text)
    return ast.literal_eval(match.group(1))


def check_necklace(text):
    domains = lean_list(text, 'domains')
    assert len(domains) == 10 and all(len(domain) == 2 for domain in domains)
    assert 'let pin : Fin 3 := 0;' in text and 'if c.val = 2' in text
    counts = Counter()
    for coloring in product(*domains):
        adjacent = zip(coloring, coloring[1:] + coloring[:1])
        if coloring[0] == 0 and all(a != b for a, b in adjacent):
            counts[coloring.count(2)] += 1
    assert counts == {2: 1, 3: 4, 4: 6}
    print('19119: 1,024 assignments, 11 proper pinned colorings. Blue counts 2, 3 and 4 occur 1, 4 and 6 times.')


def check_graph(text):
    edges, vector, left, right = [lean_list(text, name) for name in ('edges', 'x', 'left', 'right')]
    assert len(edges) == len(set(edges)) == 32 and len(vector) == 13
    assert all(0 <= i < j < len(vector) for i, j in edges)
    neighbors = [set() for _ in vector]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    energies = []
    for r in (2, 4):
        hx = [(r*r - 1 + len(ns))*vector[i] - r*sum(vector[j] for j in ns)
              for i, ns in enumerate(neighbors)]
        energies.append(sum(v * h for v, h in zip(vector, hx)))
    cuts = []
    for side in (left, right):
        assert len(side) == len(set(side)) == 6 and all(0 <= i < len(vector) for i in side)
        cuts.append(sum(len(neighbors[i] - set(side)) for i in side))
    assert energies == [320, 828] and cuts == [18, 21]
    print('17691: 13 vertices, 32 edges. Energies 320 and 828. Cut sizes 18 and 21.')


def check_circuit(text):
    gates = [(op, ast.literal_eval(args)) for op, args in
             re.findall(r'⟨\.(and|or|not), (\[[0-9, ]+\])⟩', text)]
    output = int(re.search(r'], (\d+)⟩', text).group(1))
    target = int(re.search(r'\((\d+) : ℕ\)\.testBit', text).group(1))
    assert len(gates) == 12
    for row in range(64):
        wires = [bool(row & (1 << bit)) for bit in range(6)]
        for op, inputs in gates:
            assert len(inputs) == (1 if op == 'not' else 2)
            assert all(0 <= i < len(wires) for i in inputs)
            values = [wires[i] for i in inputs]
            if op == 'not':
                wires.append(not values[0])
            elif op == 'and':
                wires.append(all(values))
            else:
                wires.append(any(values))
        assert wires[output] == bool((target >> row) & 1)
    print(f'17302: 12 gates. All 64 Boolean assignments match truth table {target}.')


def main():
    if not __debug__:
        raise SystemExit('Run without -O so that checks are active.')
    checks = {172854: check_circuit, 173612: check_graph, 175590: check_necklace}
    archive = json.loads((PACKAGE / 'comparison.json').read_bytes())
    assert len(archive['submissions']) == 28
    for row in archive['submissions']:
        if 'batch_commit' in row:
            oid = row['submitted_blob']
            path = REPOSITORY / 'evidence/lean/files' / oid / Path(row['file']).name
            data = path.read_bytes()
            header = f'blob {len(data)}\x00'.encode()
            assert hashlib.sha1(header + data).hexdigest() == oid == row['main_blob']
            checks.pop(row['number'])(data.decode())
    assert not checks


if __name__ == '__main__':
    main()
