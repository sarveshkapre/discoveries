# Nested cutoffs for one-round cycle coloring

**Preprint v1 · partial result · 12 December 2026**

Sarvesh Kapre · [Paper](paper.pdf) · [TeX](paper.tex) · [Lean replay](replay.txt) · [Cite this preprint](citation.bib)

How often can neighbors choose different colors when each vertex sees only its own independent random seed and its two neighbors’ seeds? On an oriented cycle of length at least four, a rule using 24 random bits per vertex cuts more than **0.75882437858541** of the edges in expectation. The exact optimum over all rules remains open.

## Results and scope

[Majer and Novaga](https://arxiv.org/abs/2604.14671v2), equations (1)–(2), define the directed shift constant λ₃. The probability of a color change in either direction is twice the one-to-zero probability. Thus the unrestricted supremum here is 2λ₃.

[Flin, Raevskaya, Stimpert, Suomela and Yang](https://arxiv.org/abs/2603.04235v2) gave a [recursive cutoff](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param.lean) with [exact cut probability](https://github.com/suomela/2-coloring-1-round/blob/aa04b54db9a48d7a5084e263c147607af7744498/Distributed2Coloring/UpperBound/Recursive3Param/Final.lean) of 1 − 94835/393216. We extend their construction by substituting another rule whenever all three letters lie in the middle interval. Recursion can continue for any finite number of layers. Opposite tie conventions on the left and right give a simple exact count.

| Claim | Formal evidence |
| --- | --- |
| The 24-bit construction improves the earlier cut probability by about 0.00000225538. | [Bits24](Bits24.lean) gives the 13 widths and the count over all four-letter samples. [LowerBound](LowerBound.lean) proves `NestedCut.real_probability`, `new_bound` and `compare_to_published`. |
| Within this nested family the supremum is (37 − 9ρ²)/48, where ρ is the positive root of 3ρ³ + 3ρ² + 3ρ = 1. The finite example falls short by less than 3.6 × 10⁻¹⁶. | [NestedOptimum](NestedOptimum.lean) proves `NestedCut.algebraic_bound`, `unique_nonneg`, `tight_bracket` and `bits24_gap`. The supremum gives a lower bound on 2λ₃. |
| On every finite uniform alphabet of positive size and every window length, alternating compression preserves the number of accepted words and can only increase or preserve the directed cut count. Repeated letters are included. | [Compression](Compression.lean) and [Alternating](Alternating.lean) prove `Shift.alternating_compression`. It does not imply that a maximizing rule must be nested. |

[Layers](Layers.lean) and [SumLayers](SumLayers.lean) derive the recurrence from the literal count of shifts. [RealCut](RealCut.lean) verifies the transfer to uniform real seeds by equal bins. [Envelope](Envelope.lean) bounds every finite nested rule. The formal definition of λ₃ uses Borel rules and iterated integrals. The paper explains the passage to the equivalent measurable-set formulation by Borel representatives and Fubini’s theorem.

## Reproduction

Use Lean 4.33.1 and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with the toolchain and Git available, the standard Lake commands are

```sh
lake exe cache get
lake build
lake env leanchecker -v Compression Alternating Layers SumLayers Bits24 RealCut LowerBound Envelope NestedOptimum
python3 -IB check.py
```

For this edition, all nine modules were compiled in dependency order in a clean source directory with `lean -DautoImplicit=false -o Module.olean Module.lean` and then replayed with `leanchecker -v`. This used a local cache matching the pinned revisions via `LEAN_PATH`. The online Lake download path was not tested. [The log](replay.txt) records the declarations audited with `#print axioms`. Their dependencies were limited to `propext`, `Classical.choice` and `Quot.sound`.

[check.py](check.py) independently compares the formula with direct enumeration of all four-letter samples for all 127 positive width lists through alphabet size 14. For the 24-bit example it uses the recurrence and exact rational inequalities. Tectonic can rebuild the manuscript from [paper.tex](paper.tex) and [slices.pdf](slices.pdf). The optional [figure script](figure.py) uses ReportLab.

## Credit and review

Sarvesh Kapre directed the research. OpenAI Codex developed the arguments, wrote the formal proofs and drafted the text. The implementation here is independent of the cited authors’ Lean code. Their construction is the starting point. No external peer review or historical priority is claimed. The three claims belong to one preprint and leave the original extremal problem open.
