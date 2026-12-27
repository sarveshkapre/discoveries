# Nested cutoffs for one-round cycle coloring

**Literature update.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper. [Comparison and sources](../../PRIORITY.md#cycle-cut-unequal-supremum)

**Preprint v2 · partial result · 12 December 2026**

Sarvesh Kapre · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean replay](replay.txt) · [Cite this preprint](citation.bib)

[Palomar record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000169&version=1) · [Reviewed Lean project](https://github.com/sarveshkapre/discoveries/tree/181eb88a7554550c32cb4843150161ceb82a984f/nested-cycle-cuts) · [Comparator configuration](proof/comparator.json)

The registered statements cover the centered supremum, the exact cut probability of the 24-bit rule and its strict improvement.

[Paper and citation](https://sarveshkapre.com/papers/nested-cycle-cuts/) · [Lean software DOI 10.5281/zenodo.25146782](https://doi.org/10.5281/zenodo.25146782) · [Download the proof ZIP](https://zenodo.org/records/25146782/files/nested-cycle-cuts-v2.0.0.zip?download=1)

How often can neighbors choose different colors when each vertex sees only its own independent random seed and its two neighbors’ seeds? On an oriented cycle of length at least four, a rule using 24 random bits per vertex cuts more than **0.758841614915536** of the edges in expectation.

[Version 1](https://github.com/sarveshkapre/discoveries/tree/601e106b8c6b010e3667fce123d4b0e7a7b39440/solves/nested-cycle-cuts) determined the limit of a centered construction. Version 2 beats it with just seven bits by giving the outer intervals different widths and inverting the inner color.

## Results and scope

[Majer and Novaga](https://arxiv.org/abs/2604.14671v2), equations (1)–(2), define the directed shift constant λ₃. The probability of a color change in either direction is twice the one-to-zero probability. Thus the unrestricted supremum here is 2λ₃.

[Flin, Raevskaya, Stimpert, Suomela and Yang](https://arxiv.org/abs/2603.04235v2) gave a [recursive cutoff](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param.lean) with [exact cut probability](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param/Final.lean) of 1 − 94835/393216. We extend their construction by substituting another rule whenever all three letters lie in the middle interval. Recursion can continue for any finite number of layers. Opposite tie conventions on the left and right give a simple exact count.

| Claim | Formal evidence |
| --- | --- |
| With unequal outer intervals, 24 bits improve on the earlier cut probability of Flin et al. by about 0.0000194917. | [Unequal](Unequal.lean) proves the weighted recurrence. [Flipped](Flipped.lean) proves `NestedCut.Unequal.flipped_probability` and `flipped_bound` for an explicit list of 16 pairs. |
| A seven-bit rule beats every rule in the centered family of Section 3. | [Beyond](Beyond.lean) proves `NestedCut.Unequal.beyond_centered` for the pairs (45, 48) and (20, 15). Its exact cut probability is 6365545/8388608. |
| Within the centered family the supremum is (37 − 9ρ²)/48, where ρ is the positive root of 3ρ³ + 3ρ² + 3ρ = 1. The centered 24-bit example falls short by less than 3.6 × 10⁻¹⁶. | [NestedOptimum](NestedOptimum.lean) proves `NestedCut.algebraic_bound`, `unique_nonneg`, `tight_bracket` and `bits24_gap`. The supremum gives a lower bound on 2λ₃. |
| On every finite uniform alphabet of positive size and every window length, alternating compression preserves the number of accepted words and can only increase or preserve the directed cut count. Repeated letters are included. | [Compression](Compression.lean) and [Alternating](Alternating.lean) prove `Shift.alternating_compression`. It does not imply that a maximizing rule must be nested. |

[Bits24](Bits24.lean) and [LowerBound](LowerBound.lean) give the centered 24-bit example and its original comparison. [Layers](Layers.lean) and [SumLayers](SumLayers.lean) derive the recurrence from the literal count of shifts. [RealCut](RealCut.lean) verifies the transfer to uniform real seeds by equal bins. [Envelope](Envelope.lean) bounds every finite centered rule in Section 3. The formal definition of λ₃ uses Borel rules and iterated integrals. The paper explains the passage to the equivalent measurable-set formulation by Borel representatives and Fubini’s theorem.

## Reproduction

Use Lean 4.33.1 and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with the toolchain and Git available, the standard Lake commands are

```sh
lake exe cache get
lake build
lake env leanchecker -v Compression Alternating Layers SumLayers Bits24 RealCut LowerBound Envelope NestedOptimum Unequal Beyond Flipped
python3 -IB check.py
python3 -IB check_unequal.py
```

For this edition, all twelve modules were compiled in dependency order in a clean source directory with `lean -DautoImplicit=false -o Module.olean Module.lean` and then replayed with `leanchecker -v`. This used a local cache matching the pinned revisions via `LEAN_PATH`. The online Lake download path was not tested. [The log](replay.txt) records the declarations audited with `#print axioms`. Their dependencies were limited to `propext`, `Classical.choice` and `Quot.sound`.

[check.py](check.py) independently compares the formula with direct enumeration of all four-letter samples for all 127 positive width lists through alphabet size 14. [check_unequal.py](check_unequal.py) tests the flipped construction on 494 small two-layer choices and directly counts both color marginals for every shared pair in the seven-bit example. For the larger rules both scripts use exact arithmetic and recurrences.

Tectonic can rebuild the manuscript from [paper.tex](paper.tex) and [slices.pdf](slices.pdf). The optional [figure script](figure.py) uses ReportLab.

## Credit and review

Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the formal proofs and drafted the text. The implementation here is independent of the cited authors’ Lean code. Their construction is the starting point. No external peer review or historical priority is claimed.
