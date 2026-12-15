"""Reproduce the quotient searches. Python 3.9+, C++17, GCC or Clang.
The long run takes a new directory. Checking saved outputs is read-only.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import sys

src = Path(__file__).resolve().parent
sides = range(3)
parts = range(4)
tables = (['prefix.txt', 'jobs636.txt'] +
          [f'{stem}{k}.txt' for stem in ('cover37-', 'params', 'other37-') for k in sides] +
          [f'{stem}{p}.txt' for stem in ('res636-', 'crt636-') for p in parts])


def run(path, args, data=None):
    result = subprocess.run(args, cwd=path, input=data if data is not None else b'',
                            stdout=subprocess.PIPE, check=True)
    return result.stdout


def script(path, name, *args):
    return run(path, [sys.executable, '-IB', src/(name+'.py'), *args])


def digest(path):
    lines = []
    for name in tables:
        data = (path/name).read_bytes()
        if not data.endswith(b'\n'):
            raise ValueError('truncated table '+name)
        lines.append(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
    return ''.join(lines).encode('ascii')


def check(path):
    if digest(path) != (src/'tables.sha256').read_bytes():
        raise ValueError('table hashes differ')
    if (path/'prefix.txt').read_bytes() != (src/'prefix-reference.txt').read_bytes():
        raise ValueError('prefix counts')
    for name, reference, args in [
        ('compare424','verified424', [f'cover37-{k}.txt' for k in sides] +
            [f'match{k}' for k in sides]),
        ('expand636','expansion',[]),
        ('compare636','verified636',[])]:
        data = script(path, name, *args)
        if data != (src/(reference+'.txt')).read_bytes():
            raise ValueError('check failed for '+name)
        print(data.decode('ascii').strip(), flush=True)
    print('All 19 count or input tables match. All comparisons passed.')


def generate(path, jobs):
    path.mkdir()
    for name in ('prefix37','cover37','other37','triples636','other636'):
        run(path, ['c++','-std=c++17','-O3',src/(name+'.cpp'),'-o',path/name])
    (path/'prefix.txt').write_bytes(run(path,[path/'prefix37']))
    print(script(path, 'compare424', '0','1','2').decode().strip(), flush=True)
    (path/'jobs636.txt').write_bytes(script(path,'jobs636'))
    tasks = []
    for k in sides:
        tasks.append((f'cover37-{k}', [path/'cover37', str(k),'0','26'], None))
        tasks.append((f'other37-{k}', [path/'other37'], (path/f'params{k}.txt').read_bytes()))
    data = (path/'jobs636.txt').read_bytes()
    rows = data.splitlines(keepends=True)
    for p in parts:
        tasks.append((f'crt636-{p}', [path/'other636'], b''.join(rows[p::4])))
        tasks.append((f'res636-{p}', [path/'triples636',str(p),'4'], data))

    def worker(t):
        name, args, data = t
        (path/(name+'.txt')).write_bytes(run(path, args, data))
        print(name, 'complete', flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(worker,tasks))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--verify-existing', action='store_true')
    opts = parser.parse_args()
    path = opts.directory.resolve()
    if not opts.verify_existing:
        generate(path, opts.jobs)
    check(path)


if __name__ == '__main__':
    main()
