#!/usr/bin/env python3
"""Exact counting of the full two-query star-conditioned transcript marginals.

All permutation counts are integers. Decimal is used only for logarithms.
The formula applies to Z/NZ, including composite N and both parities.
It is independent of the exhaustive-enumeration implementation.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from decimal import Decimal, localcontext
from pathlib import Path


def selected_derangements(indices: set[int]) -> dict[int, int]:
    """Compute only requested derangement numbers, retaining O(1) large ints."""
    wanted = {i for i in indices if i >= 0}
    out = {i: 0 for i in indices if i < 0}
    if not wanted:
        return out
    if 0 in wanted:
        out[0] = 1
    if 1 in wanted:
        out[1] = 0
    before, current = 1, 0
    for i in range(2, max(wanted) + 1):
        before, current = current, (i - 1) * (current + before)
        if i in wanted:
            out[i] = current
    return out


def completion_count(M: int, r: int, K: int, derangements: dict[int, int]) -> int:
    """M unmatched rows/columns, r allowed diagonal positions, exactly K fixed."""
    if not (0 <= K <= r <= M):
        return 0
    free = M - r
    return math.comb(r, K) * sum(
        math.comb(free, j) * derangements.get(M - K - j, 0)
        for j in range(free + 1)
    )


def classes(N: int) -> list[tuple[int, int]]:
    """Multiplicity of nonzero d with h solutions to 2u=d in Z/NZ."""
    if N % 2:
        return [(N - 1, 1)]
    return [(N // 2, 0), (N // 2 - 1, 2)]


def atom_types(n: int, h: int) -> list[tuple[int, int, int]]:
    """(number of atoms, prescribed fixed points, remaining diagonal positions)."""
    return [
        (h, 0, n - 2),
        (h * (n - 3) + n - 1, 0, n - 3),
        (n - 1 - h, 1, n - 3),
        ((n - 1 - h) * (n - 3), 0, n - 4),
    ]


def summarize(N: int, k: int, precision: int = 70, include_counts: bool = True) -> dict[str, object]:
    if N < 3 or not 0 <= k <= N - 1:
        raise ValueError("Require N >= 3 and 0 <= k <= N-1.")
    n = N - 1
    m = n - k
    ds = selected_derangements(set(range(m - 4, m + 1)))
    Z = math.comb(n, k) * ds[m]
    if not Z:
        raise ValueError("The conditioning event is empty.")
    factorial = math.factorial(N)
    with localcontext() as ctx:
        ctx.prec = precision
        NN, nn, zz, ff = map(Decimal, (N, n, Z, factorial))
        alpha = zz / ff
        one = Decimal(1)
        def negative_log_one_minus(x: Decimal) -> Decimal:
            """Stable -log(1-x), including x far below the precision of 1-x."""
            if not x:
                return Decimal(0)
            if x == one:
                return Decimal("Infinity")
            if x > Decimal("0.01"):
                return -(one - x).ln()
            total, power, j = x, x, 1
            while True:
                j += 1
                power *= x
                term = power / j
                new = total + term
                if new == total:
                    return total
                total = new

        ln_not_alpha = negative_log_one_minus(alpha)
        global_kl = (ff / zz).ln()
        q = one / (NN * nn)

        def kl_atom(b: Decimal, q_atom: Decimal) -> Decimal:
            return b * (b / q_atom).ln() if b else Decimal(0)

        def mi_atom(b: Decimal, q_atom: Decimal) -> Decimal:
            first = alpha * kl_atom(b, q_atom)
            beta = alpha * b / q_atom
            if beta > one and beta - one < Decimal(10) ** (5 - precision):
                beta = one
            if beta > one:
                raise ArithmeticError("P(E,F) exceeds P(F).")
            second = (
                q_atom * (one - beta) * (ln_not_alpha - negative_log_one_minus(beta))
                if beta < one else Decimal(0)
            )
            return first + second

        # d=0 has a deterministic transcript (0,0) under the conditioning event.
        root_q = one / NN
        total_kl = NN.ln()
        total_mi = mi_atom(one, root_q) + (one - root_q) * ln_not_alpha
        class_details = []
        for d_count, h in classes(N):
            if not d_count:
                continue
            a = Decimal(k) / nn
            this_kl = kl_atom(a, q)
            this_mi = mi_atom(a, q)
            mass_numerator = k * Z
            # The special atom has mass k/n; use common denominator n*Z to check.
            detail = []
            for multiplicity, f, r in atom_types(n, h):
                if multiplicity <= 0:
                    continue
                count = completion_count(n - 2, r, k - f, ds)
                b = Decimal(count) / zz
                mass_numerator += n * multiplicity * count
                this_kl += multiplicity * kl_atom(b, q)
                this_mi += multiplicity * mi_atom(b, q)
                atom = {"multiplicity": multiplicity, "fixed": f,
                        "remaining_diagonals": r, "probability": str(b)}
                if include_counts:
                    atom["count"] = str(count)
                detail.append(atom)
            assert mass_numerator == n * Z, (N, k, h, mass_numerator, n * Z)
            # Q-positive outputs impossible under P: one atom of probability 1/N
            # and 2(n-1) atoms each of probability 1/[Nn].
            omitted_q_mass = one / NN + 2 * (n - 1) * q
            this_mi += omitted_q_mass * ln_not_alpha
            total_kl += d_count * this_kl
            total_mi += d_count * this_mi
            class_details.append({"number_of_secrets": d_count, "h": h,
                                  "marginal_kl": str(this_kl), "atoms": detail})

        advice_entropy = -alpha * alpha.ln() + (one - alpha) * ln_not_alpha
        return {"N": N, "k": k, "event_count": str(Z) if include_counts else None,
                "event_probability": str(alpha), "global_kl": str(global_kl),
                "sum_transcript_kl": str(total_kl), "kl_ratio": str(total_kl / global_kl),
                "advice_entropy": str(advice_entropy),
                "sum_mutual_information": str(total_mi),
                "mutual_information_ratio": str(total_mi / advice_entropy),
                "classes": class_details}


def compare_csv(path: str) -> dict[str, object]:
    checked = 0
    max_error = Decimal(0)
    errors = []
    with open(path, newline="") as stream:
        for row in csv.DictReader(stream):
            result = summarize(int(row["n"]), int(row["k"]))
            assert int(result["event_count"]) == int(row["event_count"])
            for field in ("global_kl", "sum_transcript_kl", "kl_ratio",
                          "advice_entropy", "sum_mutual_information", "mutual_information_ratio"):
                err = abs(Decimal(str(result[field])) - Decimal(row[field]))
                max_error = max(max_error, err)
                if err > Decimal("1e-45"):
                    errors.append({"N": row["n"], "k": row["k"], "field": field,
                                   "error": str(err)})
            checked += 1
    if errors:
        raise AssertionError(errors)
    return {"rows_checked": checked, "maximum_absolute_error": str(max_error),
            "threshold": "1e-45", "all_passed": True}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--N", type=int, default=101)
    parser.add_argument("--k", type=int)
    parser.add_argument("--compare-csv")
    parser.add_argument("--output")
    parser.add_argument("--compact", action="store_true", help="Omit potentially very large integer counts.")
    args = parser.parse_args()
    result = (compare_csv(args.compare_csv) if args.compare_csv else
              summarize(args.N, args.k if args.k is not None else int(math.log(args.N)),
                        include_counts=not args.compact))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        Path(args.output).write_text(encoded)
    else:
        print(encoded)
