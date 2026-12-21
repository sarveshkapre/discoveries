# Research collaborations

## Sunidhi Ashtekar and Sarvesh Kapre

**[Exact thresholds for common intersections in union-closed families](panurge-union-thresholds/paper.pdf)** · Joint preprint, 20 December 2026. How many members of a union-closed family of sets must have size at least k before six share k points? The exact answer is (k² + 5k)/2 + 6. For k = 2, twelve sets can avoid six sharing a pair, but thirteen cannot. [Lean proof and citation](panurge-union-thresholds/README.md)

**[Universal maximizers of weighted divisor sums](switkay-divisor-maxima/paper.pdf)** · Joint preprint, 20 December 2026. Exactly seven integers satisfy [Switkay’s condition](https://oeis.org/A328549). The list skips 120 and returns at 2520, disproving the proposed initial segment. [End-to-end Lean proof, replay and citation](switkay-divisor-maxima/README.md)

For work in progress, start with the [research notes](working-notes/README.md), [question index](working-notes/QUESTIONS.md) or [ten studies](working-notes/STUDIES.md). The notes preserve drafts, negative results, search code and incomplete proof attempts. These have their own [inventory](working-notes/INVENTORY.md) and do not change the catalog counts.

The [joint manuscript index](sunidhiashtekar/manuscripts/README.md) collects 43 papers and verification notes. Each entry identifies the mathematical question, the scope of its answer and earlier work. The papers describe how the authors used AI assistance.

| Start here | What to inspect |
| --- | --- |
| [Squared totients](sunidhiashtekar/manuscripts/squared-totients/README.md) | The first two exceptions to the proposed quadratic bound in [A248035](https://oeis.org/A248035) are 33 and 482,254. The [revised paper](https://hexagonmath.org/2612.02248v1) establishes a(482,254) = 249,278,581,071 by exhaustive computation. [Verification](https://github.com/sunidhiashtekar/discoveries/tree/505635b329c749b26efc4059b6a68f9d83555796/manuscripts/squared-totients/minimum) Existence for every input remains open. |
| [Large character degrees](sunidhiashtekar/manuscripts/solvable-sylow/README.md) | The paper proves a sharp 1/p threshold for a normal abelian Sylow subgroup at derived length at most three. At length four, counterexamples have ratios arbitrarily close to one. [Six programs](sunidhiashtekar/evidence/sylow-orders/README.md) check examples for the related question about minimum Sylow orders. |
| [Coprime square-successor permutations](sunidhiashtekar/manuscripts/coprime-successor-permutations/permutations.pdf) | The positive-sign existence assertion of A229130, including the finite cases left by an earlier asymptotic argument. [Lean source](sunidhiashtekar/solves/left-to-solve/proofs/oeis-a229130.lean) |
| [Three simultaneous divisor identities](sunidhiashtekar/manuscripts/divisor-commutation/README.md) | Two multipliers turn a form of Chen’s theorem into three equalities on the same infinite family. The supplement checks the arithmetic. |
| [Primitive roots with an ordinary sum](sunidhiashtekar/manuscripts/primitive-root-sums/README.md) | A computer-assisted argument for A260947 with 362,240 finite witnesses. The complete finite certificate in Lean remains open. |
| [Sylow subgroup counterexamples](sunidhiashtekar/manuscripts/affine-sylow/README.md) | The finite verification and the written extension to a family of counterexamples. |
| [Attribution and review status](sunidhiashtekar/manuscripts/2026-12-11-results.md) | The source proofs, how other submissions used them and which claims the formal checks cover. |

## Contributed archive

[Sunidhi Ashtekar’s complete archive](sunidhiashtekar/README.md) is a snapshot of [her public repository](https://github.com/sunidhiashtekar/discoveries/tree/33458aff752b963b54828c282e0c393d6117746d) on December 12, 2026. It also contains independent work by Sunidhi, papers with other coauthors, and community contributions. The author lists, citations, license notices and attribution in each item apply to that item. The two archives keep separate catalogs so overlapping results do not inflate either set of totals.

The snapshot includes Sunidhi’s independent [Class 110 preprint](https://hexagonmath.org/2612.01523v1), its [Lean proof](sunidhiashtekar/solves/inversion-gap-count/REPLAY.md), [Lean replay archive](sunidhiashtekar/solves/left-to-solve/README.md), [research catalog](sunidhiashtekar/catalog/README.md) and [citation metadata](sunidhiashtekar/CITATION.cff). The existing Zenodo DOI refers specifically to the earlier v1.0.0 release.

## Verify the snapshot

From the root of the repository, check that the first command prints `e7456f0f3e6d76ee1bf7c5b8bde0974fd952edcc`, the Git tree of the pinned source. The two scripts check the separate catalogs and evidence. Individual mathematical packages have their own replay instructions.

```sh
git rev-parse HEAD:collaborations/sunidhiashtekar
python3 -I -B scripts/verify.py
python3 -I -B collaborations/sunidhiashtekar/scripts/verify.py
```

New work can be proposed directly here in a focused pull request. Link the relevant question, identify what changed and follow the [contribution standard](../CONTRIBUTING.md). Keep the imported files identical to the pinned revision. A future import from the [source repository](https://github.com/sunidhiashtekar/discoveries) should update that snapshot and its [recorded revision](source.json) together.
