"""Check coverage and both period tests. Use --full for all 322 billion terms."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory


def require(condition, description):
    if not condition:
        raise ValueError(description)


def cost(line):
    return sum(map(int, line.split()[-2:]))


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='use every period row, which takes hours')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    recorded = (here / 'replay.log').read_text().splitlines()
    tables = sorted(here.glob('periods-*.txt'))
    require(len(tables) == 3 and len(recorded) == 5, 'table or replay record missing')
    inputs = []
    for table, record in zip(tables, recorded[:3]):
        data = table.read_bytes()
        lines = data.splitlines(keepends=True)
        require(record == f'{table.name} {sha256(data).hexdigest()} {len(lines)} rows match replayed inputs',
                f'changed data in {table.name}')
        inputs.extend(lines if args.full else sorted(lines, key=cost)[:8])
    result = subprocess.check_output(
        [sys.executable, '-IB', 'coverage.py', '--negative-test'], cwd=here)
    require(result == (here / 'coverage.log').read_bytes(), 'coverage report changed')
    print(result.decode().strip(), flush=True)
    payload = b''.join(inputs)
    terms = sum(cost(row) for row in inputs)
    with TemporaryDirectory() as tmp:
        for index, name in enumerate(['replay', 'verify_gaps']):
            binary = str(Path(tmp) / name)
            subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall',
                            '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=all',
                            str(here / (name + '.cpp')), '-o', binary], check=True)
            bad = subprocess.run([binary], input=b'3 -10 14 -3 2 1\n', capture_output=True)
            require(bad.returncode == [1, 2][index], f'{name} did not reject the false period as expected')
            report = subprocess.check_output([binary], input=payload).decode().strip()
            print(report, flush=True)
            if args.full:
                require(report == recorded[3 + index], 'full run differs from saved replay')
            elif not index:
                require(report == f'verified {len(inputs)} periods, {terms} total terms including seeds',
                        'incomplete direct replay')
            else:
                require(report.startswith(f'checked {len(inputs)} witnesses, {terms} terms,'),
                        'incomplete gap replay')
    print('Full replay complete.' if args.full else
          'All coverage checks passed. Both programs replayed eight short rows per table.')


if __name__ == '__main__':
    run()
