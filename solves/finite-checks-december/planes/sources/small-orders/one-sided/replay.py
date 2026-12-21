"""Recompute the no-error and one-error bounds on the Mac using only local files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from matrices import classify, exceptional_cells, host, two_error_patterns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent))
from check_construction import check


def main(out, workers):
    out.mkdir(parents=True, exist_ok=True)
    program = out/'clean-search'
    subprocess.run(['clang++', '-std=c++20', '-O3', str(HERE/'search.cpp'), '-o', program], check=True)
    rows = subprocess.check_output([program, '--hosts'], text=True).splitlines()
    assert len(rows) == 448
    for w, line in enumerate(rows, 64):
        assert list(map(int, line.split())) == [w, *host(w)]
    counts, rectangles = classify()
    print('448 wirings; 15 ordered hosts; multiplicities by representative:', counts, flush=True)
    print('Verified rectangle covers:', rectangles, flush=True)

    # Small rectangle covers handle the omitted representatives in every required degree.
    # Eight rectangles suffice from degree six onwards; check the two lower degrees here.
    jobs = []
    for w in (265, 267, 283, 301):
        degree = 0 if w in (265, 267) else 5
        jobs.append((w, degree, (), 1))
        for (i,j), multiplicity in exceptional_cells(w).items():
            # A higher-degree compulsory column rules out more row supports immediately.
            if host(w)[i].bit_count() > host(w)[j].bit_count():
                i, j = j, i
            jobs.append((w, degree, (i,j), multiplicity))

    def solve(job):
        w, d, cell, count = job
        result = subprocess.check_output([program, *map(str, (w,d,*cell))], text=True)
        wire, degree, i, j, maximum, slope, at_four, supports, families = map(int, result.split())
        assert (wire,degree,i,j) == (w,d,*(cell or (-1,-1)))
        misses = int(bool(cell))
        assert at_four <= 28 + misses and supports > 0 and families >= supports
        if degree:
            assert maximum <= 38 + misses
        else:
            assert slope <= 10
        return w, d, i, j, maximum, slope, at_four, supports, families, count

    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(solve, jobs))
    with (out/'counts.tsv').open('w') as f:
        print('wiring degree point line upper max_slope upper_at_four supports families orbit',
              file=f)
        for row in results:
            print(*row, file=f)
    for w in (265, 267, 283, 301):
        clean, *one = [r for r in results if r[0] == w]
        assert sum(r[-1] for r in one) == sum(v.bit_count() for v in host(w))
        print(f'Wiring {w}: {len(one)} orbits, {sum(r[-1] for r in one)} exceptional cells. '
              f'Clean / one-error upper bounds at degree four: {clean[6]} / {max(r[6] for r in one)}. '
              f'At degree {clean[1] or 6}: '
              f'{(clean[4] if clean[1] else clean[6]+2*clean[5])} / {max(r[4] for r in one)}.')
    pairs = [(w, mark, count) for w in (265,267)
             for mark, count in two_error_patterns(w).items()]
    def solve_two(job):
        w, mark, count = job
        line = subprocess.check_output([program, str(w), '6', *map(str, mark)], text=True)
        wire, degree, r, c, upper, _, _, supports, families = map(int, line.split())
        assert (wire,degree,r,c) == (w,6,*mark[:2]) and upper <= 50
        return w, *mark, upper, supports, families, count
    with ThreadPoolExecutor(max_workers=workers) as pool:
        two = list(pool.map(solve_two, pairs))
    with (out/'two-errors.tsv').open('w') as f:
        print('wiring row1 col1 row2 col2 same_row same_col upper supports families orbit', file=f)
        for row in two:
            print(*row, file=f)
    for w in (265,267):
        part = [row for row in two if row[0] == w]
        print(f'Two errors, wiring {w}: {len(part)} orbits, {sum(row[-1] for row in part)} '
              f'patterns, maximum true-edge ceiling {max(row[7] for row in part)}.')
    for q in (3,4,5):
        print(check(q))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('out', type=Path)
    p.add_argument('--workers', type=int, choices=range(1,9), default=2)
    args = p.parse_args()
    main(args.out.resolve(), args.workers)
