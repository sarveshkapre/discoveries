#!/usr/bin/env python3
"""Independent exact enumeration for the sentinel-combiner results.

Uses only Python's standard library. This file was developed independently of
the main verifier. It enumerates finite acceptance models, not implementations
of secure cryptography. The base model intentionally has no secrecy: it is used
only to audit acceptance, equality, probability, and independence claims.

Run:
    python3 independent_verifier.py [--output PATH]

All probabilities are exact fractions. An assertion failure exits nonzero.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
from typing import Iterable


Key = tuple[tuple[int, int], ...]  # one (tag, base public/secret token) per slot
LocalCiphertext = tuple[str, int, int]
Ciphertext = tuple[LocalCiphertext, ...]


def probability(numerator: int, denominator: int) -> dict[str, int | str]:
    value = Fraction(numerator, denominator)
    return {
        "numerator": value.numerator,
        "denominator": value.denominator,
        "fraction": str(value),
    }


def wrapped_decaps(key: tuple[int, int], ct: LocalCiphertext) -> int | None:
    """Finite toy base: a normal ciphertext is accepted only by its own token."""
    tag, base_value = key
    kind, ciphertext_tag, payload = ct
    if ciphertext_tag != tag:
        return None
    if kind == "sentinel" and payload == -1:
        return 0
    if kind == "normal" and payload == base_value:
        return payload
    return None


def accepted(key: Key, ct: Ciphertext) -> bool:
    return all(wrapped_decaps(k, c) is not None for k, c in zip(key, ct, strict=True))


def ciphertext_alphabet(q: int, m: int) -> tuple[LocalCiphertext, ...]:
    return tuple(
        [("sentinel", t, -1) for t in range(q)]
        + [("normal", t, b) for t in range(q) for b in range(m)]
    )


def key_samples(tags: Iterable[tuple[int, ...]], ms: tuple[int, ...]) -> list[Key]:
    bases = list(product(*(range(m) for m in ms)))
    # Preserve repeated samples of a tag: they encode nonuniform distributions.
    return [tuple(zip(t, b, strict=True)) for t in tags for b in bases]


def count_success(
    tags: list[tuple[int, ...]],
    qs: tuple[int, ...],
    ms: tuple[int, ...],
    *,
    enumerate_full_transcripts: bool,
) -> dict:
    """Compare existential acceptance, public-sentinel attack, and tag equality.

    In full mode, independently construct every complete ciphertext and evaluate
    decapsulation, then intersect whole-transcript acceptance sets. In local
    mode, enumerate every local ciphertext for every local key pair; a product
    ciphertext witness exists precisely when every local intersection is nonempty.
    The local mode avoids exponential complete-ciphertext enumeration for n=15.
    """
    assert len(qs) == len(ms) > 0
    assert all(q > 0 for q in qs) and all(m > 0 for m in ms)
    assert all(len(t) == len(qs) for t in tags)
    keys = key_samples(tags, ms)
    local_alphabets = tuple(ciphertext_alphabet(q, m) for q, m in zip(qs, ms, strict=True))
    all_cts: list[Ciphertext] | None = None
    full_accepts: dict[Key, frozenset[int]] = {}
    if enumerate_full_transcripts:
        all_cts = list(product(*local_alphabets))
        for key in set(keys):
            full_accepts[key] = frozenset(
                index for index, ct in enumerate(all_cts) if accepted(key, ct)
            )

    local_overlap: list[dict[tuple[tuple[int, int], tuple[int, int]], bool]] = []
    for q, m, alphabet in zip(qs, ms, local_alphabets, strict=True):
        table = {}
        local_keys = list(product(range(q), range(m)))
        for left, right in product(local_keys, repeat=2):
            table[(left, right)] = any(
                wrapped_decaps(left, ct) is not None
                and wrapped_decaps(right, ct) is not None
                for ct in alphabet
            )
        local_overlap.append(table)

    wins = sentinel_wins = equal_tags_distinct_keys = overlap_pairs = 0
    tag_collision_pairs = 0
    for left, right in product(keys, repeat=2):
        local_exists = all(
            table[(kl, kr)]
            for table, kl, kr in zip(local_overlap, left, right, strict=True)
        )
        if enumerate_full_transcripts:
            full_exists = bool(full_accepts[left] & full_accepts[right])
            assert full_exists == local_exists
        else:
            full_exists = local_exists
        sentinel = tuple(("sentinel", t, -1) for t, _ in left)
        sentinel_works = accepted(left, sentinel) and accepted(right, sentinel)
        tags_equal = all(kl[0] == kr[0] for kl, kr in zip(left, right, strict=True))
        assert full_exists == sentinel_works == tags_equal
        overlap_pairs += full_exists
        tag_collision_pairs += tags_equal
        wins += full_exists and left != right
        sentinel_wins += sentinel_works and left != right
        equal_tags_distinct_keys += tags_equal and left != right
    assert wins == sentinel_wins == equal_tags_distinct_keys

    # Independently count collisions on the tag sample space, including weights.
    tag_equal_count = sum(a == b for a, b in product(tags, repeat=2))
    tag_cp = Fraction(tag_equal_count, len(tags) ** 2)
    base_vectors = list(product(*(range(m) for m in ms)))
    base_equal_count = sum(a == b for a, b in product(base_vectors, repeat=2))
    base_cp = Fraction(base_equal_count, len(base_vectors) ** 2)
    observed = Fraction(wins, len(keys) ** 2)
    entropy_formula = tag_cp * (1 - base_cp)
    assert observed == entropy_formula

    return {
        "coordinates": len(qs),
        "tag_sample_count": len(tags),
        "distinct_tag_vectors": len(set(tags)),
        "key_sample_count": len(keys),
        "ordered_key_pair_count": len(keys) ** 2,
        "ciphertext_mode": "all complete transcripts" if all_cts is not None else "all local transcripts",
        "complete_ciphertext_count": len(all_cts) if all_cts is not None else None,
        "overlap_pair_count": overlap_pairs,
        "successful_distinct_public_key_pair_count": wins,
        "public_sentinel_success_count": sentinel_wins,
        "advantage": probability(wins, len(keys) ** 2),
        "tag_collision_probability": str(tag_cp),
        "base_tuple_collision_probability": str(base_cp),
        "entropy_formula": str(entropy_formula),
        "status": "PASS",
    }


def independent_case(qs: tuple[int, ...], ms: tuple[int, ...]) -> dict:
    tags = list(product(*(range(q) for q in qs)))
    result = count_success(tags, qs, ms, enumerate_full_transcripts=True)
    expected = Fraction(1, prod(qs)) * (1 - Fraction(1, prod(ms)))
    assert Fraction(result["advantage"]["fraction"]) == expected
    return {
        "case": "independent uniform heterogeneous tags",
        "tag_alphabet_sizes": list(qs),
        "base_token_alphabet_sizes": list(ms),
        "independent_formula": str(expected),
        **result,
    }


def linear_case(d: int) -> dict:
    rows = list(range(1, 1 << d))
    # Bit operations implement the dot product directly; no rank routine is used.
    tags = [tuple((row & seed).bit_count() & 1 for row in rows) for seed in range(1 << d)]
    n = len(rows)
    for i, j in combinations(range(n), 2):
        joint = Counter((t[i], t[j]) for t in tags)
        assert joint == Counter({(0, 0): 1 << (d - 2), (0, 1): 1 << (d - 2),
                                 (1, 0): 1 << (d - 2), (1, 1): 1 << (d - 2)})
    # Two possible base tokens at one coordinate keep full key counts manageable;
    # all other base token distributions are degenerate and independent.
    ms = (2,) + (1,) * (n - 1)
    result = count_success(tags, (2,) * n, ms, enumerate_full_transcripts=(d == 2))
    observed = Fraction(result["advantage"]["fraction"])
    correct = Fraction(1, (1 << d) * 2)
    invalid_independence_prediction = Fraction(1, (1 << n) * 2)
    assert observed == correct
    assert observed > invalid_independence_prediction
    return {
        "case": "pairwise independent binary linear tags",
        "seed_dimension": d,
        "row_vectors_as_binary_integers": rows,
        "pairwise_coordinate_distributions_checked": n * (n - 1) // 2,
        "rank_formula_advantage": str(correct),
        "invalid_product_of_marginals": str(invalid_independence_prediction),
        **result,
    }


def sparse_seed_case(n: int, security_bits: int = 2) -> dict:
    """Audit the sparse-label separation and every literal ciphertext mask.

    The small generator here is explicitly NOT a cryptographic PRG. It checks
    dimensions, sparse-label probabilities, special-branch semantics, and exact
    equality of complete combiner inputs. Cryptographic PRG security is an
    assumption in the theorem, not something these finite experiments establish.
    """
    lam = security_bits
    r = lam
    component_seed_bits = 2 * lam + r
    raw_tail_bits = component_seed_bits - lam
    generator_output_bits = (n - 1) * component_seed_bits + lam
    assert generator_output_bits >= 2 * n * lam
    assert generator_output_bits + raw_tail_bits == n * component_seed_bits

    def label_map(index: int, active_seed: int) -> int:
        return ((2 * index + 1) * active_seed + index) % (1 << (2 * lam))

    images = [{label_map(i, s) for s in range(1 << lam)} for i in range(n)]
    assert all(len(image) <= 1 << lam for image in images)

    # Independent components have uniform labels. This toy normal branch maps
    # two normal ciphertexts to distinct nonzero keys; accepted specials map to 0.
    # Enumerate the same-key binding relation directly for every possible label.
    independent_same_key_wins = []
    for index in range(n):
        count = 0
        ciphertexts = [("normal", 1, 0), ("normal", 2, 0)] + [
            ("special", s, b) for s in range(1 << lam) for b in range(2)
        ]
        for label in range(1 << (2 * lam)):
            outputs: dict[int, list[LocalCiphertext]] = {}
            for ct in ciphertexts:
                kind, payload, flag = ct
                value = payload if kind == "normal" else (
                    0 if label_map(index, payload) == label else None
                )
                if value is not None:
                    outputs.setdefault(value, []).append(ct)
            win = any(len(set(preimages)) >= 2 for preimages in outputs.values())
            count += win
            assert win == (label in images[index])
        assert Fraction(count, 1 << (2 * lam)) <= Fraction(1, 1 << lam)
        independent_same_key_wins.append(count)

    mask_results = []
    for mask in range(1 << n):
        selected = tuple(i for i in range(n) if (mask >> i) & 1)
        omitted = tuple(i for i in range(n) if not ((mask >> i) & 1))
        changed_index = omitted[0] if omitted else 0
        identical_input_count = 0
        tested_seeds = 0
        for active_seed in range(1 << lam):
            for raw_tail in range(1 << raw_tail_bits):
                labels = tuple(label_map(i, active_seed) for i in range(n))
                left = tuple(("special", active_seed, 0) for _ in range(n))
                right_list = list(left)
                right_list[changed_index] = ("special", active_seed, 1)
                right = tuple(right_list)
                assert left != right
                assert all(label_map(i, ct[1]) == labels[i] for i, ct in enumerate(left))
                assert all(label_map(i, ct[1]) == labels[i] for i, ct in enumerate(right))
                # The public-key tuple may include arbitrary derived base fields;
                # it is fixed across the two decapsulations in the same-key game.
                public_key_tuple = (labels, raw_tail)
                left_input = ((0,) * n, tuple(left[i] for i in selected), public_key_tuple)
                right_input = ((0,) * n, tuple(right[i] for i in selected), public_key_tuple)
                identical_input_count += left_input == right_input
                tested_seeds += 1
        assert tested_seeds == 1 << component_seed_bits
        assert identical_input_count == (tested_seeds if omitted else 0)
        mask_results.append({
            "selected_ciphertext_indices": selected,
            "changed_index": changed_index,
            "master_seeds_checked": tested_seeds,
            "distinct_ciphertext_same_combiner_input_count": identical_input_count,
        })
    return {
        "case": "sparse-label seeded binding separation",
        "coordinates": n,
        "toy_security_bits": lam,
        "component_seed_bits": component_seed_bits,
        "master_seed_bits": component_seed_bits,
        "active_seed_bits": lam,
        "raw_tail_bits": raw_tail_bits,
        "G0_output_bits": generator_output_bits,
        "full_generator_output_bits": generator_output_bits + raw_tail_bits,
        "label_bits": 2 * lam,
        "label_range_sizes": [len(image) for image in images],
        "independent_same_key_successes_per_coordinate": independent_same_key_wins,
        "independent_label_sample_count": 1 << (2 * lam),
        "all_literal_masks": mask_results,
        "cryptographic_PRG_security_tested": False,
        "status": "PASS",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cases = [
        independent_case((2, 2, 2), (2, 2, 2)),
        independent_case((2, 3, 5), (2, 3, 2)),
        independent_case((2, 3, 4, 2), (2, 2, 1, 1)),
        *(linear_case(d) for d in (2, 3, 4)),
        {
            "case": "nonuniform correlated tag distribution",
            **count_success(
                [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, 0)],
                (2, 2, 2), (2, 1, 1), enumerate_full_transcripts=True,
            ),
        },
        sparse_seed_case(3),
        sparse_seed_case(4),
    ]
    result = {
        "status": "PASS",
        "verifier": "independent_verifier.py",
        "arithmetic": "exact integers and fractions; no floating point",
        "scope": "finite acceptance and probability models; not a cryptographic implementation audit",
        "case_count": len(cases),
        "cases": cases,
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
