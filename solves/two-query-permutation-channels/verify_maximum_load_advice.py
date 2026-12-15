#!/usr/bin/env python3
"""Exhaustively verify maximum-pivot advice information inequalities on small N."""

import argparse
import csv
import itertools
import math
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path


def verify(N):
    count = math.factorial(N)
    acount = Counter()
    fcount = [Counter() for _ in range(N)]
    joints = [Counter() for _ in range(N)]
    max_loads = Counter()
    hits = 0
    for sigma in itertools.permutations(range(N)):
        loads = [0] * N
        for d, y in enumerate(sigma):
            loads[(d + y) % N] += 1
        maximum = max(loads)
        pivot = loads.index(maximum)
        advice = (pivot, sigma[pivot])
        max_loads[maximum] += 1
        acount[advice] += 1
        for d, y in enumerate(sigma):
            j = (d + y) % N
            answer = sigma[j]
            transcript = (y, answer)
            fcount[d][transcript] += 1
            joints[d][(advice, transcript)] += 1
            if (j, answer) == advice:
                hits += 1
                assert (pivot - y) % N == d
    total_max = sum(m * frequency for m, frequency in max_loads.items())
    assert hits == total_max
    with localcontext() as ctx:
        ctx.prec = 60
        NN, num = Decimal(N), Decimal(count)
        mu = Decimal(total_max) / num
        entropy = sum(-Decimal(c) / num * (Decimal(c) / num).ln() for c in acount.values())
        information = Decimal(0)
        for d in range(N):
            for (advice, transcript), c in joints[d].items():
                ratio = Decimal(c * count) / Decimal(acount[advice] * fcount[d][transcript])
                information += Decimal(c) / num * ratio.ln()
        lower_bound = mu * (NN * mu / 2).ln() - mu
        assert information >= lower_bound - Decimal("1e-50")
        assert entropy <= 2 * NN.ln() + Decimal("1e-50")
        # Verify the product-measure event probability directly from marginals.
        q_num = 0
        for advice, ca in acount.items():
            pivot, value = advice
            for d in range(N):
                q_num += ca * fcount[d][((pivot - d) % N, value)]
        q = Decimal(q_num) / Decimal(N * count * count)
        assert q <= 2 / (NN * NN)
        p = mu / NN
        binary_kl = p * (p / q).ln()
        if p < 1:
            binary_kl += (1 - p) * ((1 - p) / (1 - q)).ln()
        assert information >= NN * binary_kl - Decimal("1e-50")
        # Validate the combinatorial moment calculations directly.
        for k in range(1, N // 2 + 1):
            # Check the final probability bound against the full load distribution.
            tail = Decimal(sum(c for m, c in max_loads.items() if m >= k)) / num
            kk = Decimal(k)
            denominator = (Decimal(math.factorial(k)) * (2 * kk.sqrt()).exp() / NN
                           + (1 - 1 / NN) * (kk * kk / (NN - 2 * kk + 1)).exp())
            assert tail >= 1 / denominator - Decimal("1e-50")
        return {"N": N, "permutations": count, "mean_max_load": str(mu),
                "advice_entropy_nats": str(entropy), "sum_mutual_information_nats": str(information),
                "information_entropy_ratio": str(information / entropy),
                "information_per_storage_bit_nats": str(information / (2 * math.ceil(math.log2(N)))),
                "information_storage_nats_ratio": str(information / (2 * math.ceil(math.log2(N)) * Decimal(2).ln())),
                "theorem_lower_bound": str(lower_bound), "hit_probability": str(p),
                "product_event_probability": str(q), "binary_kl_lower_bound": str(NN * binary_kl),
                "max_load_distribution": repr(dict(sorted(max_loads.items())))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-N", type=int, default=9)
    parser.add_argument("--output", default="results/maximum_load_verification.csv")
    args = parser.parse_args()
    rows = [verify(N) for N in range(3, args.max_N + 1)]
    target = Path(args.output)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    print(f"Verified {len(rows)} sizes, {sum(r['permutations'] for r in rows)} permutations.")
