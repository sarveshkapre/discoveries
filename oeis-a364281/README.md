# An exponential limit for distinct cycle lengths

For the distinct-length count weighted by the number of ways to order the labels, the ratio to n! tends to the base of the natural logarithm. The proof bounds the loss from repeated lengths in an ordered composition.

## Scope

Kapre’s statement submission closed without merging. This package checks the displayed sum. RoaringRagnar gave the accepted proof of the marked-cycle asymptotic.  
[Left to Solve](https://lefttosolve.com/p/oeis-a364281) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/63174)

The formal result concerns the displayed sum in the conjecture of Václav Kotešovec for the sequence of Alois P. Heinz. It does not formalize the bijection to permutations. The separate permutation formulation is cited for comparison.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  The weighted count of sets of distinct lengths, divided by n!, tends to exp(1).
- [`KapreA364281.distinctCount_loss`](Development.lean)  
  The deficit for distinct lengths among ordered compositions is bounded by the displayed binomial term.

## Sources and earlier formalizations

- Alois P. Heinz, Václav Kotešovec. [OEIS A364281](https://oeis.org/A364281). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/evidence/lean/files/6b721d5f75a10458a8b7c15c01e6a9b9ad8cce31/oeis-a364281.lean). The formal statement from the public archive. Its placeholder has been replaced by an explicit proposition. The separate proof by Sarvesh Kapre is licensed here under Apache 2.0.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/45010). Statement and discussion by Sarvesh Kapre. The status of this pull request is separate from the proof in this project.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/proofs/oeis-a364281.lean). The other proof uses a permutation formulation and discusses the distinct-length sum from the earlier submission.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/63174). The related public contribution by @RoaringRagnar. No proof code from this separate submission is imported here.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
