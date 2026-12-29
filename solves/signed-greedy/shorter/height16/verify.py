"""Recheck the finite exclusions and the period witness. Python 3.9+, C++17."""
import argparse
from hashlib import sha256
from math import comb, gcd
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TABLES = [(3, 51), (4, 20), (5, 16)]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def total(n, height):
    """Number of sum-one vectors in a centered box before removing zero endpoints."""
    target = 1 + n * height
    width = 2 * height + 1
    return sum((-1)**i * comb(n, i) * comb(target - i*width + n - 1, n-1)
               for i in range(target // width + 1))


def terms(row):
    return row[-2] + row[-1]


def payload(rows):
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows).encode('ascii')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument('--full', action='store_true', help='replay every period with both implementations')
    scope.add_argument('--longest', action='store_true', help='replay the exact longest period witness')
    parser.add_argument('--shard', nargs=2, type=int, metavar=('INDEX', 'COUNT'),
                        help='in full mode, run only bin INDEX (0-based) out of COUNT')
    args = parser.parse_args()
    if args.shard and (not args.full or not 0 <= args.shard[0] < args.shard[1] <= 256):
        parser.error('sharding requires --full and 0 <= INDEX < COUNT <= 256')
    files = {f'periods-{m}-{h}.txt' for m, h in TABLES} | {'longest.txt'}
    for entry in (HERE / 'data.sha256').read_text().splitlines():
        digest, name = entry.split()
        require(name in files, 'unexpected or duplicate table')
        require(sha256((HERE / name).read_bytes()).hexdigest() == digest, f'changed file {name}')
        files.remove(name)
    require(not files, 'missing data digest')
    cov = subprocess.check_output([sys.executable, '-IB', 'coverage.py', '--negative-test'], cwd=HERE)
    require(cov.replace(b'Rejected missing, duplicate and zero-period rows\n', b'')
            == (HERE / 'coverage.log').read_bytes(), 'coverage counts changed')
    require(cov.count(b'Rejected missing, duplicate and zero-period rows') == 3, 'negative tests missing')
    print(cov.decode().strip(), flush=True)
    data = []
    sample = []
    for n, h in TABLES:
        rows = [tuple(map(int, s.split())) for s in (HERE / f'periods-{n}-{h}.txt').read_text().splitlines()]
        count = total(n,h) - 2*total(n-1,h) + total(n-2,h)
        require((str(n)+' '+str(h)+' '+str(count)+' ').encode() in cov, 'independent count disagrees')
        data.extend(rows)
        sample.extend(sorted(rows, key=terms)[:8])
        if n == 5:
            for level in (15, 16):
                sample.extend(sorted((r for r in rows if max(map(abs,r[1:6])) == level), key=terms)[:8])
    require(len(data) == 104270 and sum(map(terms, data)) == 4534289915391, 'unexpected table size')
    cert = tuple(map(int,(HERE / 'longest.txt').read_text().split()))
    longest = max(data, key=lambda r: r[-1])
    require(len(cert) == 13 and cert[:8] == longest, 'wrong long witness')
    p, span = cert[7], cert[-2] - cert[-1]
    require(span >= p and gcd(p, span) == 1, 'least period not certified by this span')
    print(f'Longest row has period {p} and translation {span}. Their gcd is 1.', flush=True)
    work = data if args.full else [longest] if args.longest else sample
    if args.shard:
        index, count = args.shard
        loads = [0] * count
        work = []
        for row in sorted(data, key=terms, reverse=True):
            i = loads.index(min(loads))
            loads[i] += terms(row)
            if i == index:
                work.append(row)
        require(sum(loads) == 4534289915391 and sum(map(terms, work)) == loads[index], 'shard error')
    print(f'Checking {len(work)} rows with {sum(map(terms,work))} terms.', flush=True)
    with TemporaryDirectory() as tmp:
        for mode in ('direct', 'gaps', 'record'):
            binary = str(Path(tmp)/mode)
            subprocess.run([os.environ.get('CXX','c++'), '-std=c++17','-O3','-Wall','-Wextra',
                            '-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',
                            str(HERE / (mode+'.cpp')), '-o', binary], check=True)
            # A correct five-entry rule with a deliberately false period of one.
            bad = subprocess.run([binary], input=b'5 -15 -13 16 16 -3 4 1\n', capture_output=True)
            require(bad.returncode == (2 if mode == 'gaps' else 1), f'{mode} missed the false period')
            if mode == 'record':
                if longest in work:
                    block = [longest]
                else:
                    block = [r for r in sample if r[0] == 5]
            else:
                block = work
            out = subprocess.check_output([binary], input=payload(block)).decode().strip()
            size = len(block)
            amount = sum(map(terms, block))
            if mode == 'direct':
                require(out == f'verified {size} periods, {amount} total terms including seeds', out)
            elif mode == 'gaps':
                require(out.startswith(f'checked {size} witnesses, {amount} terms,'), out)
            else:
                records = [tuple(map(int, r.split())) for r in out.splitlines()]
                require(len(records) == size and all(x == y[:8] and len(y) == 13 for x,y in zip(block,records)),
                        'incomplete dot-product replay')
                if longest in block:
                    require(records == [cert], 'longest witness failed exact span replay')
                out = f'additional original-coefficient replay passed for {size} rows'
            print(out, flush=True)
    if args.full and not args.shard:
        print('Full verification passed.')
    elif not args.full and not args.longest:
        print('Coverage, corruption tests and a short sample passed. Long rows were not replayed.')


if __name__ == '__main__':
    main()
