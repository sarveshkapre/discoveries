# Maximum orders and generating series of mixed chordal rings

For mixed chordal rings of diameter at least three, the predicted order is both attainable and maximal. A formal power series identity gives the generating function with the specified initial terms.

## Scope

The graph follows the directed ring and two-way chord convention in Definition 7 of Reyes, Dalfó and Fiol. The odd-diameter case was known. The even cases concern their second conjecture. A separate theorem treats their third conjecture for multirings of diameter 2r with r odd, where the maximum order is 2(r² + 1). The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For mixed chordal rings of diameter at least three, the predicted order is both attainable and maximal. A formal power series identity gives the generating function with the specified initial terms.
- [`MixedRing.multi_exact_odd_radius`](Development.lean)  
  For odd r, the greatest order of a mixed chordal multiring of diameter 2r is 2(r² + 1).

## Sources and earlier formalizations

- Sarvesh Kapre. [Maximum orders and generating series of mixed chordal rings](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a374622.md). Formalizes.
- [OEIS A374622](https://oeis.org/A374622). Background.
- [Reyes, Dalfó, and Fiol, Conjecture 2](https://doi.org/10.3390/sym16091135). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a374622.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a374622.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
