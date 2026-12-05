# The 14-gate minimum for three-by-three matching

Circuit complexity · Computer-assisted lower bound and Lean components

## Three-by-three matching needs 14 monotone gates

**Question.** What is the smallest two-input AND/OR circuit deciding whether a three-by-three bipartite graph has a perfect matching?

**Result.** A computer-assisted lower bound matches the known 14-gate construction on all 512 graphs. Lean checks the upper bound and the gate-elimination lemmas.

[Problem source](<https://pequalnp.com/desk/row?gap=L-meta-17390>) · [Original problem](<https://github.com/open-goat/pequalnp-proofs/discussions/21642>) · [Public result](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19932334>) · [Claim record](../../catalog/records/pnp-guide-matching-three.md)

## Attribution and scope

The project supplied the 14-gate upper construction. The contribution is a computer-assisted lower bound in the fan-in-two monotone DAG model. Both binary AND and binary OR cost one gate, and gates can be reused. Allowing negation changes the question.

## Replay

[Proof and earlier work](source/README.md) · [Lean upper witness](source/Upper.lean) · [Elimination lemmas](source/Frontier.lean) · [Pinned source](https://github.com/sarveshkapre/pequalnp-proofs/tree/ed4522394a157e751c48986f3ee9009a2f133e92/notes/matching-three-monotone)

Run both standard-library Python implementations. The first checks the known upper construction against all 512 input graphs. The second enumerates labeled restrictions independently. A complete Lean derivation of the computational lower bound remains open.

```sh
python3 -I -B source/verify.py
python3 -I -B source/independent.py
```

[Verification record](verification.md) · [Machine-readable provenance](source.json)
