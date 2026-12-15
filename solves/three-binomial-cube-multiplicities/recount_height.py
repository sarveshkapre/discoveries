"""Check the two historical residue tables and independently count normalized gap ratios."""
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
study = here / 'originals' / 'eleven'
groups = {}
for line in (study / 'verification.txt').read_text().splitlines():
    heading = re.match(r'Independent prime group (first|second) ', line)
    if heading:
        current = groups[heading[1]] = {}
        continue
    row = re.fullmatch(r'(\d+) (\d+) (0x[0-9a-f]+)', line)
    if row:
        prime, count = map(int, row.groups()[:2])
        mask = int(row[3], 16)
        residues = [i for i in range(prime) if mask >> i & 1]
        assert mask.bit_length() <= prime and len(residues) == count
        assert prime not in current
        current[prime] = residues

assert len(groups['first']) == 24 and len(groups['second']) == 20
assert groups['first'].keys().isdisjoint(groups['second'])
with tempfile.TemporaryDirectory() as scratch:
    binary = Path(scratch) / 'verify_height'
    subprocess.run(['c++', '-std=c++17', '-O2', study / 'verify_height.cpp', '-o', binary], check=True)
    for label, table in groups.items():
        path = Path(scratch) / (label + '.txt')
        path.write_text(''.join(f'{prime} {items}\n' for prime, items in table.items()))
        print(label, subprocess.check_output([binary, path], text=True).strip())
