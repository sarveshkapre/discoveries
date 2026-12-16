"""Check the first span beyond 64 with two independent enumerations and algebraic tests."""
import csv
import io
import itertools
import math
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'residue-sieve'))
from sieve import certificate, normalized_forms
from common_endpoint import certify as common_endpoint

SPAN = 65
SMALL_PRIMES = (11, 17, 19, 31, 41)


def pairings(values):
    if not values:
        yield ()
        return
    for index in range(1, len(values)):
        for remaining in pairings(values[1:index] + values[index + 1:]):
            yield ((values[0], values[index]), *remaining)


def check_distinct():
    @lru_cache(None)
    def rank_witness(p, key):
        return certificate(key, p, (3, 4)) > 0
    sets = survivors = 0
    counts = Counter()
    for middle in itertools.combinations(range(1, SPAN), 4):
        pts = (0, *middle, SPAN)
        if math.gcd(*pts) != 1:
            continue
        sets += 1
        if any(len({a % p for a in pts}) == 6 for p in SMALL_PRIMES):
            continue
        survivors += 1
        for pairs in pairings(pts):
            for p in (67, 71, 73, 79, 83, 89, 97):
                if rank_witness(p, min(normalized_forms(pairs, p))):
                    counts[p] += 1
                    break
            else:
                raise ValueError(f'Unresolved matching {pairs}')
    assert (sets, survivors, sum(counts.values())) == (634880, 4699, 4699 * 15)
    return f'{sets:,} primitive six-endpoint sets; {survivors:,} survived the five-prime sieve; certified matchings by prime {sorted(counts.items())}'


def checked_binary(name, old, tmp):
    # Change only the range guard and the size of its corresponding lookup arrays.
    source = (ROOT / 'overlap64' / (name + '.cpp')).read_text()
    assert source.count(old) == 1
    patched = tmp / (name + '.cpp')
    patched.write_text(source.replace(old, old.replace('64', '65')))
    binary = tmp / name
    subprocess.run(['c++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-pedantic',
                    str(patched), '-o', str(binary)], check=True)
    return binary


def census(tmp):
    binary = checked_binary('two_cubes', 'bound=64', tmp)
    expected = {'overlap': {3: 1, 4: 18, 5: 30}, 'complement': {2: 1, 3: 6, 4: 4, 5: 0, 6: 15}}
    total = 0
    for group, weights in expected.items():
        hard = tmp / (group + '.tsv')
        options = ['complement'] if group == 'complement' else []
        output = subprocess.check_output([binary, '65', '65', hard, *options], text=True)
        rows = list(csv.DictReader(io.StringIO(output), delimiter='\t'))
        assert [int(row['endpoints']) for row in rows] == list(weights)
        for r in rows:
            k = int(r['endpoints'])
            n = weights[k] * math.comb(64, k - 2)
            assert int(r['span']) == 65 and int(r['excluded']) == n and int(r['unresolved']) == 0
            total += n
        assert not hard.read_bytes()
    def all_multisets(n):
        return math.comb(math.comb(n, 2) + 2, 3)
    assert total == all_multisets(66) - 2*all_multisets(65) + all_multisets(64)
    return f'Two-cube interpolation: all {total:,} translated support multisets of exact span 65 excluded (dilations included).'


def check_overlaps(tmp):
    binary = checked_binary('aggregate', 'limit = 64', tmp)
    hard = tmp / 'first.tsv'
    end = tmp / 'remaining.tsv'
    result = subprocess.check_output([binary, '65', '65', hard], text=True)
    rows = list(csv.DictReader(io.StringIO(result), delimiter='\t'))
    assert [int(r['endpoints']) for r in rows] == [3, 4, 5]
    weights = {3: 1, 4: 18, 5: 30}
    for r in rows:
        k = int(r['endpoints'])
        assert int(r['span']) == 65 and sum(int(v) for key,v in r.items() if key not in ('span','endpoints')) == weights[k]*math.comb(64,k-2)
    count = sum(int(r['unresolved']) for r in rows)
    assert len(hard.read_text().splitlines()) == count
    subprocess.run([sys.executable, '-I', str(ROOT/'overlap64'/'aggregate_finish.py'), hard, end],
                   stdout=subprocess.PIPE, check=True)
    assert not end.read_bytes()
    # Independent of both compiled enumerations: enumerate the shared endpoint
    # and the at most three other endpoints, fixing the translated extremes.
    common = 0
    for k in (2, 3, 4):
        for interior in itertools.combinations(range(1,SPAN), k-2):
            pts = (0,*interior,SPAN)
            for anchor in pts:
                offsets = tuple(v-anchor for v in pts if v != anchor)
                for triple in itertools.combinations_with_replacement(offsets,3):
                    if set(triple) == set(offsets):
                        assert common_endpoint(triple) != 'inconclusive'
                        common += 1
    # All three pairs identical are counted from both ends.
    assert common-1 == 1+6*64+4*math.comb(64,2)
    return f'Aggregate overlap finish: all {count:,} residual cases excluded. Shared-endpoint offset check: {common-1:,} distinct supports excluded.'


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as t, ThreadPoolExecutor(max_workers=3) as executor:
        tmp = Path(t)
        checks = [executor.submit(census, tmp), executor.submit(check_overlaps,tmp), executor.submit(check_distinct)]
        for check in checks:
            print(check.result(), flush=True)
