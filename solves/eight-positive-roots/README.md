# Eight positive roots for a shifted product of two trinomials

Paper · Palomar registration

Archived software DOI [10.5281/zenodo.25657190](https://doi.org/10.5281/zenodo.25657190) · [Download the proof ZIP](https://zenodo.org/records/25657190/files/eight-positive-roots.zip?download=1)

## Eight positive roots for a shifted product of trinomials

**Question.** Can a nonzero polynomial 1 + fg have nine distinct positive roots when each factor has at most three terms?

**Result.** Proved an upper bound of eight in every degree. Together with hedanbaomi’s earlier construction attaining eight, this determines the exact maximum.

[Original problem](<https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex>) · [Matching example](<https://github.com/open-goat/pequalnp-proofs/pull/13871>) · [Claim record](../../catalog/records/eight-positive-roots-upper.md)

## Attribution and scope

NathanNT posed the bound in the sparse-root questions. Hedanbaomi supplied the earlier example attaining eight. The registered theorem establishes the matching upper bound for all degrees and counts distinct positive real roots.

The author credits Codex for assistance with the Lean argument and exact certificate checks. Palomar records the formal statement and its pinned source.

## Paper and formal evidence

[Preprint PDF](paper.pdf) · [BibTeX](citation.bib) · [Paper page](https://sarveshkapre.com/papers/eight-positive-roots/) · [Manuscript source](paper.tex)

Manuscript edition v1.0.0, dated 2026-12-01. [Palomar entry, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000034&version=1) · [Exact source revision](https://github.com/sarveshkapre/eight-positive-roots/tree/6d650fe316d1d3160f038f885e4b77d25a7e8c8a) · [Implemented theorems](proof/Solution.lean)

- `SparseRootBound.eight_positive_roots`

## Replay

The package pins Lean and Mathlib. From this directory, install the toolchain selected by `proof/lean-toolchain` and run the following commands. The cache download requires network access.

```sh
cd proof
lake exe cache get
lake build
```

`Challenge.lean` is the registry’s statement template and contains placeholders. `Solution.lean` exposes the implemented declarations. The [comparator configuration](proof/comparator.json) names the precise targets.

Run `python3 -I -B check_certificates.py` for the support orders, polynomial sign certificates and the prior construction’s nine alternating signs.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
