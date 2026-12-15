#!/usr/bin/env python3
"""Exhaustive checks for the adaptive permutation entropy construction.

Uses only the Python standard library. Counts and probability identities are
checked exactly; divergences are evaluated with 60-digit Decimal arithmetic.
This is a finite verification of examples, not a proof of the asymptotic theorem.
"""
from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path


def derangement(n: int) -> int:
    if n == 0:
        return 1
    a, b = 1, 0
    for j in range(2, n + 1):
        a, b = b, (j - 1) * (a + b)
    return b


def kl_counts(pc: Counter, qc: Counter, pn: int, qn: int) -> Decimal:
    total = Decimal(0)
    for cell, count in pc.items():
        assert count > 0 and qc[cell] > 0
        a = Decimal(count) / Decimal(pn)
        ratio = Decimal(count * qn) / Decimal(qc[cell] * pn)
        total += a * ratio.ln()
    return total


def binary_kl(a: Decimal, b: Decimal) -> Decimal:
    answer = Decimal(0)
    if a:
        answer += a * (a / b).ln()
    if a != 1:
        answer += (1-a) * ((1-a)/(1-b)).ln()
    return answer


def check_n(n: int) -> list[dict]:
    q = [Counter() for _ in range(n)]
    p = [[Counter() for _ in range(n)] for _ in range(n)]
    sizes = Counter()
    for sigma in itertools.permutations(range(n)):
        k = None
        if sigma[0] == 0:
            k = sum(sigma[d] == (-d) % n for d in range(1, n))
            sizes[k] += 1
        for d in range(n):
            y = sigma[d]
            pair = (y, sigma[(d + y) % n])
            q[d][pair] += 1
            if k is not None:
                p[k][d][pair] += 1
    qn = math.factorial(n)
    for d in range(n):
        assert sum(q[d].values()) == qn
        if d:
            # U[F_d=(-d,0)] = 1/[n(n-1)].
            assert q[d][((-d) % n, 0)] * n * (n-1) == qn
    rows = []
    for k in range(n):
        count = math.comb(n-1, k) * derangement(n-1-k)
        assert sizes[k] == count, (n, k, sizes[k], count)
        if not count:
            continue
        for d in range(n):
            assert sum(p[k][d].values()) == count
            if d:
                assert p[k][d][((-d) % n, 0)] * (n-1) == count * k
        glob = (Decimal(qn) / Decimal(count)).ln()
        per_d = [kl_counts(p[k][d], q[d], count, qn) for d in range(n)]
        total = sum(per_d, Decimal(0))
        assert abs(per_d[0] - Decimal(n).ln()) < Decimal('1e-50')
        a = Decimal(k) / Decimal(n-1)
        b = Decimal(1) / Decimal(n*(n-1))
        event_bound = Decimal(n).ln() + (n-1)*binary_kl(a, b)
        assert total + Decimal('1e-48') >= event_bound
        pi = Decimal(count) / Decimal(qn)
        entropy = -pi*pi.ln()-(1-pi)*(1-pi).ln() if pi != 1 else Decimal(0)
        mi_sum = Decimal(0)
        for d in range(n):
            pc0 = q[d] - p[k][d]
            mi_sum += pi*per_d[d] + (1-pi)*kl_counts(pc0, q[d], qn-count, qn)
        assert mi_sum + Decimal('1e-48') >= pi*total
        row = {
            'n': n, 'k': k, 'permutations': qn, 'event_count': count,
            'event_probability': str(pi), 'global_kl': str(glob),
            'sum_transcript_kl': str(total), 'event_kl_lower': str(event_bound),
            'kl_ratio': str(total/glob),
            'advice_entropy': str(entropy), 'sum_mutual_information': str(mi_sum),
            'mutual_information_ratio': str(mi_sum/entropy),
        }
        if 1 <= k <= n-3:
            coarse = Decimal(n).ln()+k*Decimal(k*n).ln()-k
            denom = Decimal(3*n*math.factorial(k)).ln()
            assert glob <= denom + Decimal('1e-48')
            assert event_bound + Decimal('1e-48') >= coarse
            assert mi_sum/entropy + Decimal('1e-48') >= coarse/(denom+1)
            row['theorem_kl_ratio_lower'] = str(coarse/denom)
            row['theorem_mi_ratio_lower'] = str(coarse/(denom+1))
        else:
            row['theorem_kl_ratio_lower'] = ''
            row['theorem_mi_ratio_lower'] = ''
        rows.append(row)
    return rows


def analytic_rows() -> list[dict]:
    rows = []
    values = [101, 10007, 2**31-1, 2**61-1, 2**127-1, 2**256]
    for n in values:
        k = int(Decimal(n).ln())
        numerator = Decimal(n).ln()+k*Decimal(k*n).ln()-k
        denominator = Decimal(3*n*math.factorial(k)).ln()
        rows.append({'n':n, 'k':k,
                     'global_kl_upper':str(denominator),
                     'sum_transcript_kl_lower':str(numerator),
                     'kl_ratio_lower':str(numerator/denominator),
                     'mi_ratio_lower':str(numerator/(denominator+1))})
    return rows


def write_csv(path: Path, rows: list[dict]) -> None:
    with path.open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-n', type=int, default=9)
    ap.add_argument('--output', type=Path, default=Path('results'))
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with localcontext() as ctx:
        ctx.prec = 60
        all_rows = []
        for n in range(3, args.max_n+1):
            rows = check_n(n)
            all_rows.extend(rows)
            print(f'n={n}: all {math.factorial(n)} permutations, {len(rows)} nonempty conditioning events verified', flush=True)
        ar = analytic_rows()
        write_csv(args.output/'exhaustive_checks.csv', all_rows)
        write_csv(args.output/'analytic_bounds.csv', ar)
        summary = {'status':'PASS', 'precision_decimal_digits':60,
                   'n_values':list(range(3,args.max_n+1)),
                   'total_permutations':sum(math.factorial(n) for n in range(3,args.max_n+1)),
                   'conditioning_cases':len(all_rows),
                   'exact_checks':['event counts','per-coordinate event marginals', 'reference marginals'],
                   'numerical_checks':['full transcript KL','data processing lower bound','one-bit mutual information identity','stated finite bounds'],
                   'scope':'finite exhaustive validation; the asymptotic statement requires the mathematical proof'}
        (args.output/'verification_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
