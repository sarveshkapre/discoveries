# Parity and successive ratios of initial-permutable binary words

Paper · Palomar registration

Archived software DOI [10.5281/zenodo.25657270](https://doi.org/10.5281/zenodo.25657270) · [Download the proof ZIP](https://zenodo.org/records/25657270/files/initial-permutable-words.zip?download=1)

[Growth theorem and Lean proof](../initial-permutable-growth/README.md) · The separate growth result explains why the nth roots converge even though the successive ratios oscillate.

## Successive ratios of initial-permutable binary words

**Question.** Does the ratio of consecutive terms of OEIS A297789 tend to two?

**Result.** The ratios have no real limit. A bound at indices 8t + 1 combines with Li-yao Xia’s earlier dyadic identity. Kagey and Sloane had already suggested nonconvergence.

[Original problem](<https://oeis.org/A297789>) · [Earlier dyadic identity](<https://math.stackexchange.com/a/2624346>) · [Claim record](../../catalog/records/a297789-ratio.md)

## Oddness of the initial-permutable word count

**Question.** Is the count of initial-permutable binary words up to complementation odd at every index greater than four?

**Result.** A suffix-pairing involution proves that every term of OEIS A297789 after the fourth is odd.

[Original problem](<https://math.stackexchange.com/a/2624346>) · [Claim record](../../catalog/records/a297789-parity.md)

## Attribution and scope

Kagey and Sloane had suggested nonconvergence. Li-yao Xia had already proved the dyadic identity used in the ratio argument. The suffix-pairing proof establishes the parity assertion separately.

Kapre selected the problem and directed the audit. Codex helped develop the argument, write the manuscript and implement the independent Lean checks.

## Paper and formal evidence

[Preprint PDF](paper.pdf) · [BibTeX](citation.bib) · [Paper page](https://sarveshkapre.com/papers/initial-permutable-words/) · [Manuscript source](paper.tex)

Manuscript edition v1.0.0, dated 2026-11-28. [Palomar entry, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000003&version=1) · [Exact source revision](https://github.com/sarveshkapre/initial-permutable-words/tree/178d2b5ea4d27e590b4d65b0bcfa728f7e02b80c) · [Implemented theorems](proof/Solution.lean)

- `WordResults.nonconvergence`
- `WordResults.parity`
- `WordResults.upperBound`

## Replay

The package pins Lean and Mathlib. From this directory, install the toolchain selected by `proof/lean-toolchain` and run the following commands. The cache download requires network access.

```sh
cd proof
lake exe cache get
lake build
```

`Challenge.lean` is the registry’s statement template and contains placeholders. `Solution.lean` exposes the implemented declarations. The [comparator configuration](proof/comparator.json) names the precise targets.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
