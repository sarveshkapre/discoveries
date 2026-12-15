"""Replay chronological PHP(5,4) JSON certificates in Solareyon's format."""

import argparse
import json
from itertools import combinations
from pathlib import Path


def replay(lines):
    """Each line is [signed literals, null or [positive parent, negative parent, pivot]]."""
    bank = {frozenset(range(4 * p + 1, 4 * p + 5)) for p in range(5)}
    for h in range(1, 5):
        for p, q in combinations(range(5), 2):
            bank.add(frozenset({-(4 * p + h), -(4 * q + h)}))

    clauses = []
    axioms = 0
    for index, (literals, reason) in enumerate(lines):
        if not all(type(v) is int and 1 <= abs(v) <= 20 for v in literals):
            raise ValueError(f"Invalid literal at line {index}")
        clause = frozenset(literals)
        if reason is None:
            if clause not in bank:
                raise ValueError(f"Invalid axiom at line {index}")
            axioms += 1
        else:
            a, b, pivot = reason
            if not all(type(i) is int and 0 <= i < index for i in (a, b)):
                raise ValueError(f"Invalid parent index at line {index}")
            if type(pivot) is not int or not 1 <= pivot <= 20:
                raise ValueError(f"Invalid pivot at line {index}")
            pos, neg = clauses[a], clauses[b]
            if pivot not in pos or -pivot not in neg:
                raise ValueError(f"Missing signed pivot at line {index}")
            if clause != (pos - {pivot}) | (neg - {-pivot}):
                raise ValueError(f"Incorrect child at line {index}")
        clauses.append(clause)
    if frozenset() not in clauses:
        raise ValueError("The trace never derived the empty clause")
    return len(clauses), axioms


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--max-lines", type=int)
    args = parser.parse_args()
    total, axioms = replay(json.loads(args.certificate.read_text()))
    print(f"Valid PHP(5,4) refutation: {total} lines, {axioms} axioms, {total - axioms} resolutions.")
    if args.max_lines is not None and total > args.max_lines:
        parser.exit(1, f"Exceeds the {args.max_lines}-line limit.\n")
