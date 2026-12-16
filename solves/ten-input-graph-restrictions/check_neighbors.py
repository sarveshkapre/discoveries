"""Evaluate the restricted sample, the four lookup tables and both seven-input core matches."""
from ast import literal_eval
from collections import Counter
import json
from pathlib import Path
import re

here = Path(__file__).resolve().parent
engine = (here / 'GraphEngine.lean').read_text()
faces = (here / 'GraphFaces.lean').read_text()
conditional = (here / 'Conditional.lean').read_text()
cases = {r['id']: r for r in json.loads((here / 'neighboring-graphs.json').read_text())['cases']}


def edges(text):
    return [(int(a), int(b)) for a, b in re.findall(r'\(x (\d+) && x (\d+)\)', text)]


def output(word, graph):
    return any(word & (1 << a) and word & (1 << b) for a, b in graph)


def vertices(word, columns, bit):
    return sum(((columns[i] >> bit) & 1) << i for i in range(word))


if not __debug__:
    raise SystemExit('Run without Python optimization.')
constants = {int(i): int(word, 16) for i, word in re.findall(r'^def bigNat_(\d+) : Nat := (0x[\da-f]+)$', engine, re.M)}
size = int(re.search(r'^def NN : Nat := (\d+)$', engine, re.M)[1])
assert size == 1920
columns = [constants[int(i)] for i in re.findall(r'bigNat_(\d+)', re.search(r'^def rawP .*? := (.*)$', engine, re.M)[1])]
assert len(columns) == 10
present = constants[0] | ((1 << 64) - 1) | (constants[0] << size)
words = {i: vertices(10, columns, i) for i in range(2 * size) if (present >> i) & 1}
for pos, word in words.items():
    assert output(word, cases[136220]['edges']) == bool((constants[13] >> pos) & 1)
print(f'136220: {len(words):,} active sample positions, {len(set(words.values()))} distinct inputs; every target bit agrees.')
rows = []
for depth in range(1, 5):
    layer = literal_eval(re.search(rf'^def rt{depth} .*? := (.*)$', engine, re.M)[1])
    named = {(int(i), int(t)) for i, t in re.findall(rf'^theorem face_{depth}_(\d+).*?, (\d+)\) = true', faces, re.M)}
    assert set(layer) == named and len(set(layer)) == len(layer)
    assert all(mask.bit_count() == depth and 1 <= mask < 1024 for mask, _ in layer)
    rows.extend(layer)
    print(f'{depth} fixed inputs: {len(layer)} masks; lower bounds {min(k for _, k in layer)}–{max(k for _, k in layer)}.')
assert len(set(mask for mask, _ in rows)) == 256
assert Counter(k for mask, k in rows if mask.bit_count() == 1) == {13: 4, 14: 6}
text = conditional.split('theorem PEqualNP.Outside.Side136418 :', 1)[1].split(':= by')[0]
statements = re.findall(r'HasCircuitSize (\d+) \(fun x : Fin \d+ → Bool => (.*?)\) t → (\d+) ≤ t\)', text)
assert [(int(n), int(bound)) for n, _, bound in statements] == [(7, 12), (7, 12), (10, 17)]
left, right, target = (set(edges(expr)) for _, expr, _ in statements)
assert right - left == {(3, 6)} and left <= right
assert target == set(map(tuple, cases[136418]['edges']))
transfer = (here / 'CoreTransfer.lean').read_text()
def defined_edges(name):
    return edges(re.search(rf'def {name} \(x : Fin \d+ → Bool\) : Bool :=\n  ([^\n]+)', transfer)[1])
assert left == set(defined_edges('sideCore')) and right == set(defined_edges('sideAugmented'))
perm = literal_eval(re.search(r'def vertexMap .*? := \((\[.*?\])', transfer)[1])
assert sorted(perm) == list(range(7))
for y in range(128):
    local_input = sum(((y >> j) & 1) << i for i, j in enumerate(perm))
    assert output(local_input, left) == output(y, defined_edges('archiveCore'))
    assert output(y, right) == output(y, defined_edges('archiveAugmented'))
print('136418: both seven-input predicates match the archived core statements on all 128 inputs apiece. The 9-edge core needs a relabeling; the 10-edge core uses the same labels.')
