# Research collaborations

## Sunidhi Ashtekar and Sarvesh Kapre

For work in progress, start with the [research notes](working-notes/README.md), [question index](working-notes/QUESTIONS.md) or [ten studies](working-notes/STUDIES.md). The notes preserve drafts, negative results, search code and incomplete proof attempts. These have their own [inventory](working-notes/INVENTORY.md) and do not change the catalog counts.

The [joint manuscript index](sunidhiashtekar/manuscripts/README.md) collects 41 papers and verification notes. Each entry identifies the mathematical question, the scope of its answer and earlier work. The papers describe how the authors used AI assistance.

| Start here | What to inspect |
| --- | --- |
| [Squared totients](sunidhiashtekar/manuscripts/squared-totients/minimum/README.md) | The first two exceptions to the proposed quadratic bound in [A248035](https://oeis.org/A248035) are 33 and 482,254. Our [Hexagon preprint](https://hexagonmath.org/2612.02248v1) gives the exact minimum 249,278,581,071 at the second exception. [Wolfram MathWorld](https://mathworld.wolfram.com/TotientFunction.html) cites this result. [Three-page PDF](sunidhiashtekar/manuscripts/squared-totients/minimum/minimum.pdf). Its [earlier version](sunidhiashtekar/manuscripts/squared-totients/bound.pdf) gave bounds. Existence for every input remains open. |
| [Large character degrees](sunidhiashtekar/manuscripts/solvable-sylow/README.md) | The [Hexagon preprint](https://hexagonmath.org/2612.01835v1) proves a sharp 1/p threshold for a normal abelian Sylow subgroup at derived length at most three. At length four, counterexamples have ratios arbitrarily close to one. [Six programs](sunidhiashtekar/evidence/sylow-orders/README.md) check examples for the related question about minimum Sylow orders. |
| [Coprime square-successor permutations](sunidhiashtekar/manuscripts/coprime-successor-permutations/permutations.pdf) | The positive-sign existence assertion of A229130, including the finite cases left by an earlier asymptotic argument. [Lean source](sunidhiashtekar/solves/left-to-solve/proofs/oeis-a229130.lean) |
| [Three simultaneous divisor identities](sunidhiashtekar/manuscripts/divisor-commutation/README.md) | Two multipliers turn a form of Chen’s theorem into three equalities on the same infinite family. The supplement checks the arithmetic. |
| [Primitive roots with an ordinary sum](sunidhiashtekar/manuscripts/primitive-root-sums/README.md) | A computer-assisted argument for A260947 with 362,240 finite witnesses. The complete finite certificate in Lean remains open. |
| [Sylow subgroup counterexamples](sunidhiashtekar/manuscripts/affine-sylow/README.md) | [Palomar registered the Lean proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000045&version=1) of the counterexample of order 2,880 and the disproof of Simon’s conjecture. The paper extends the example to a family. [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49045696787). |
| [Attribution and review status](sunidhiashtekar/manuscripts/2026-12-11-results.md) | The source proofs, how other submissions used them and which claims the formal checks cover. |

## Contributed archive

[Sunidhi Ashtekar’s complete archive](sunidhiashtekar/README.md) is a snapshot of [her public repository](https://github.com/sunidhiashtekar/discoveries/tree/505635b329c749b26efc4059b6a68f9d83555796) on December 15, 2026. It also contains independent work by Sunidhi, papers with other coauthors, and community contributions. The author lists, citations, license notices and attribution in each item apply to that item. The two archives keep separate catalogs so overlapping results do not inflate either set of totals.

The snapshot includes Sunidhi’s independent [Class 110 preprint](https://hexagonmath.org/2612.01523v1), its [Lean proof](sunidhiashtekar/solves/inversion-gap-count/REPLAY.md) and [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000044&version=1), [Lean replay archive](sunidhiashtekar/solves/left-to-solve/README.md), [research catalog](sunidhiashtekar/catalog/README.md) and [citation metadata](sunidhiashtekar/CITATION.cff). The existing Zenodo DOI refers specifically to the [December 6 v1.0.0 release](https://doi.org/10.5281/zenodo.24908767).

## Verify the snapshot

From the root of the repository, check that the first command prints `dfc9b387003cf1d2e6c5dd8eecb47d977286dc56`, the Git tree of the pinned source. The two scripts check the separate catalogs and evidence. Individual mathematical packages have their own replay instructions.

```sh
git rev-parse HEAD:collaborations/sunidhiashtekar
python3 -I -B scripts/verify.py
python3 -I -B collaborations/sunidhiashtekar/scripts/verify.py
```

New work can be proposed directly here in a focused pull request. Link the relevant question, identify what changed and follow the [contribution standard](../CONTRIBUTING.md). Keep the imported files identical to the pinned revision. A future import from the [source repository](https://github.com/sunidhiashtekar/discoveries) should update that snapshot and its [recorded revision](source.json) together.
