# Research collaborations

## Sunidhi Ashtekar and Sarvesh Kapre

For work in progress, start with the [research notes](working-notes/README.md), [question index](working-notes/QUESTIONS.md) or [ten studies](working-notes/STUDIES.md). The notes preserve drafts, negative results, search code and incomplete proof attempts. These have their own [inventory](working-notes/INVENTORY.md) and do not change the catalog counts.

The [joint manuscript index](sunidhiashtekar/manuscripts/README.md) collects 39 papers and verification notes. Each entry identifies the mathematical question, the scope of its answer and earlier work. The papers describe how the authors used AI assistance.

| Start here | What to inspect |
| --- | --- |
| [Coprime square-successor permutations](sunidhiashtekar/manuscripts/coprime-successor-permutations/permutations.pdf) | The positive-sign existence assertion of A229130, including the finite cases left by an earlier asymptotic argument. [Lean source](sunidhiashtekar/solves/left-to-solve/proofs/oeis-a229130.lean) |
| [Three simultaneous divisor identities](sunidhiashtekar/manuscripts/divisor-commutation/README.md) | Two multipliers turn a form of Chen’s theorem into three equalities on the same infinite family. The supplement checks the arithmetic. |
| [Primitive roots with an ordinary sum](sunidhiashtekar/manuscripts/primitive-root-sums/README.md) | A computer-assisted argument for A260947 with 362,240 finite witnesses. The complete finite certificate in Lean remains open. |
| [Sylow subgroup counterexamples](sunidhiashtekar/manuscripts/affine-sylow/README.md) | The finite verification and the written extension to a family of counterexamples. |
| [Attribution and review status](sunidhiashtekar/manuscripts/2026-12-11-results.md) | The source proofs, how other submissions used them and which claims the formal checks cover. |

## Contributed archive

[Sunidhi Ashtekar’s complete archive](sunidhiashtekar/README.md) is a snapshot of [her public repository](https://github.com/sunidhiashtekar/discoveries/tree/5fccd178dbe562388e1a4225f2014569bbee7d80) on December 11, 2026. It also contains independent work by Sunidhi, papers with other coauthors, and community contributions. The author lists, citations, license notices and attribution in each item apply to that item. The two archives keep separate catalogs so overlapping results do not inflate either set of totals.

The snapshot includes the independent [Class 110 inversion-sequence proof](sunidhiashtekar/solves/inversion-gap-count/REPLAY.md), [Lean replay archive](sunidhiashtekar/solves/left-to-solve/README.md), [research catalog](sunidhiashtekar/catalog/README.md) and [citation metadata](sunidhiashtekar/CITATION.cff). The existing Zenodo DOI refers specifically to the earlier v1.0.0 release.

## Verify the snapshot

From the root of the repository, check that the first command prints `479c28b3a0a5c5d52e269e268f0e6d8decace6f6`, the Git tree of the pinned source. The two scripts check the separate catalogs and evidence. Individual mathematical packages have their own replay instructions.

```sh
git rev-parse HEAD:collaborations/sunidhiashtekar
python3 -I -B scripts/verify.py
python3 -I -B collaborations/sunidhiashtekar/scripts/verify.py
```

New work can be proposed directly here in a focused pull request. Link the relevant question, identify what changed and follow the [contribution standard](../CONTRIBUTING.md). Keep the December 11 snapshot intact. A future import from the [source repository](https://github.com/sunidhiashtekar/discoveries) should update that snapshot and its [recorded revision](source.json) together.
