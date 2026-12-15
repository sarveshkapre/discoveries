#!/usr/bin/env python3
"""Independent exact arithmetic check of the P(5), P(6) degree/list bounds.

This checks finite scalar relaxations, not graph existence and not Lean proofs.
The graph-to-inequality arguments require the accompanying mathematical proof.
No third-party modules, solver output, randomness, or floating-point arithmetic.
"""

import json
from fractions import Fraction


def degree_moment(s, D, total):
    """Exhaust all degree choices 2 <= z_i <= D by exact dynamic programming."""
    states = {0: (0, ())}
    for _ in range(s):
        next_states = {}
        for used, (value, witness) in states.items():
            for z in range(2, D + 1):
                if used + z > total:
                    break
                new = value + z * (z - 1) // 2
                old = next_states.get(used + z)
                if old is None or new > old[0]:
                    next_states[used + z] = (new, witness + (z,))
        states = next_states
    return states.get(total)


def high_degree_penalty(s, sigma, T, threshold):
    """Relax the number of high-degree doubles; exhaust their integer excess."""
    delta = Fraction(T * T + 1, threshold - 2)
    penalties = {}
    for j in range(3, s + 1):
        b = (j - 1) ** 2 + j * (j - 1) * delta
        penalties[j - 2] = b.numerator // b.denominator
    states = {0: (0, ())}
    for used in range(sigma + 1):
        if used not in states:
            continue
        value, witness = states[used]
        for excess, penalty in penalties.items():
            if used + excess > sigma:
                continue
            new = value + penalty
            old = states.get(used + excess)
            if old is None or new > old[0]:
                states[used + excess] = (new, witness + (excess + 2,))
    return states[sigma], penalties


def audit(s):
    E0 = s * s - 4 * s - 1
    threshold = s**4 - 8 * s**3 + 20 * s * s - 15 * s + 6
    assert threshold >= E0 * E0 + 4
    assert threshold > s**3 - 6 * s * s + 14 * s - 6
    max_total = -1
    rows = []
    tested = 0
    for E in range(E0 + 1):
        for sigma in range(E + 1):
            T = E - sigma
            D = s + T + 1
            moment = degree_moment(s, D, 2 * D + sigma)
            if moment is None:
                continue
            (penalty, high), terms = high_degree_penalty(s, sigma, T, threshold)
            total = moment[0] + penalty
            assert total <= threshold - 2, (s, E, sigma, total)
            max_total = max(max_total, total)
            tested += 1
            if E == E0:
                rows.append({
                    "sigma": sigma,
                    "T": T,
                    "D": D,
                    "moment_max": moment[0],
                    "degree_witness": moment[1],
                    "penalty_max": penalty,
                    "high_degree_witness": high,
                    "penalty_by_excess": terms,
                    "total_bound": total,
                })
    assert max_total == threshold - 2
    return {
        "s": s,
        "threshold_r": threshold,
        "E0": E0,
        "parameter_pairs_tested": tested,
        "maximum_scalar_bound": max_total,
        "contradictory_minimum_r_minus_one": threshold - 1,
        "E0_rows": rows,
    }


if __name__ == "__main__":
    print(json.dumps({
        "scope": "Exact scalar bound verification, not graph enumeration or kernel proof",
        "results": [audit(5), audit(6)],
    }, indent=2))
