# Research collaborations

## Sunidhi Ashtekar and Sarvesh Kapre

**[Powers and oscillations in Quet's recurrence](three-proofs-2026/papers/quet-oscillations.pdf)** · Compare the two plots on page 1. The second plot samples just the left endpoints of the arcs in the first. The change of scale explains how small errors can add up.

**[When five squares decide a packing](three-proofs-2026/papers/square-lists.pdf)** · Start with the 22 squares on page 1. The ordinary shelf arrangement runs out of height. A quarter turn after the first shelf makes the same list fit.

**[The cost of winning balanced districts](three-proofs-2026/papers/balanced-districts.pdf)** · With 342 voters a party can win with 95 votes in either 36 or 37 districts. Add one voter. The cost stays at 95, but the even option disappears for good.

[Lean proofs, prior work and citations](three-proofs-2026/README.md) · Three joint preprints, 30 December 2026.

**[Exact thresholds for common intersections in union-closed families](panurge-union-thresholds/paper.pdf)** · Joint preprint, 20 December 2026. How many members of a union-closed family of sets must have size at least k before six share k points? The exact answer is (k² + 5k)/2 + 6. For k = 2, twelve sets can avoid six sharing a pair, but thirteen cannot. [Lean proof and citation](panurge-union-thresholds/README.md)

**[Universal maximizers of weighted divisor sums](switkay-divisor-maxima/paper.pdf)** · Joint preprint, 20 December 2026. Exactly seven integers satisfy [Switkay’s condition](https://oeis.org/A328549). The list skips 120 and returns at 2520, disproving the proposed initial segment. [End-to-end Lean proof, replay and citation](switkay-divisor-maxima/README.md)

For work in progress, start with the [research notes](working-notes/README.md), [question index](working-notes/QUESTIONS.md) or [ten studies](working-notes/STUDIES.md). The notes preserve drafts, negative results, search code and incomplete proof attempts. These have their own [inventory](working-notes/INVENTORY.md) and do not change the catalog counts.

The [joint manuscript index](manuscripts.md) collects 46 papers and verification notes. Each entry identifies the mathematical question, the scope of its answer and earlier work. The papers describe how the authors used AI assistance.

| Start here | What to inspect |
| --- | --- |
| [Squared totients](sunidhiashtekar/manuscripts/squared-totients/minimum/README.md) | The first two exceptions to the proposed quadratic bound in [A248035](https://oeis.org/A248035) are 33 and 482,254. The [revised paper](https://hexagonmath.org/2612.02248v1) establishes a(482,254) = 249,278,581,071 by exhaustive computation. [Verification](https://github.com/sunidhiashtekar/discoveries/tree/505635b329c749b26efc4059b6a68f9d83555796/manuscripts/squared-totients/minimum) · [Cited by Wolfram MathWorld](https://mathworld.wolfram.com/TotientFunction.html). Existence for every input remains open. |
| [Large character degrees](sunidhiashtekar/manuscripts/solvable-sylow/README.md) | The paper proves a sharp 1/p threshold for a normal abelian Sylow subgroup at derived length at most three. At length four, counterexamples have ratios arbitrarily close to one. [Six programs](sunidhiashtekar/evidence/sylow-orders/README.md) check examples for the related question about minimum Sylow orders. |
| [Coprime square-successor permutations](sunidhiashtekar/manuscripts/coprime-successor-permutations/permutations.pdf) | The positive-sign existence assertion of A229130, including the finite cases left by an earlier asymptotic argument. [Lean source](sunidhiashtekar/solves/left-to-solve/proofs/oeis-a229130.lean) |
| [Three simultaneous divisor identities](sunidhiashtekar/manuscripts/divisor-commutation/README.md) | Two multipliers turn a form of Chen’s theorem into three equalities on the same infinite family. The supplement checks the arithmetic. |
| [Primitive roots with an ordinary sum](sunidhiashtekar/manuscripts/primitive-root-sums/README.md) | A computer-assisted argument for A260947 with 362,240 finite witnesses. The complete finite certificate in Lean remains open. |
| [Sylow subgroup counterexamples](sunidhiashtekar/manuscripts/affine-sylow/README.md) | The finite verification and the written extension to a family of counterexamples. |
| [Attribution and review status](sunidhiashtekar/manuscripts/2026-12-11-results.md) | The source proofs, how other submissions used them and which claims the formal checks cover. |

## Contributed archive

[Sunidhi Ashtekar’s complete archive](sunidhiashtekar/README.md) is a snapshot of [her public repository](https://github.com/sunidhiashtekar/discoveries/tree/ae67c87fb16202fe177419a8192c717dbd0ef819) on December 15, 2026. It also contains independent work by Sunidhi, papers with other coauthors, and community contributions. The author lists, citations, license notices and attribution in each item apply to that item. The two archives keep separate catalogs so overlapping results do not inflate either set of totals.

The snapshot includes Sunidhi’s independent [Class 110 preprint](https://hexagonmath.org/2612.01523v1), its [Lean proof](sunidhiashtekar/solves/inversion-gap-count/REPLAY.md), [Lean replay archive](sunidhiashtekar/solves/left-to-solve/README.md), [research catalog](sunidhiashtekar/catalog/README.md) and [citation metadata](sunidhiashtekar/CITATION.cff). The existing Zenodo DOI refers specifically to the earlier v1.0.0 release.

## Verify the snapshot

From the root of the repository, check that the first command prints `e5fb413bb7753b8a7d1097a5986defb91594028d`, the Git tree of the pinned source. The two scripts check the separate catalogs and evidence. Individual mathematical packages have their own replay instructions.

```sh
git rev-parse HEAD:collaborations/sunidhiashtekar
python3 -I -B scripts/verify.py
python3 -I -B collaborations/sunidhiashtekar/scripts/verify.py
```

New work can be proposed directly here in a focused pull request. Link the relevant question, identify what changed and follow the [contribution standard](../CONTRIBUTING.md). Keep the imported files identical to the pinned revision. A future import from the [source repository](https://github.com/sunidhiashtekar/discoveries) should update that snapshot and its [recorded revision](source.json) together.
