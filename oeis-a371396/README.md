# Maximum order of chordal rings of even diameter

For r at least two, the largest order of a chordal ring in the specified bipartite model at diameter 2r is 6r² − 2r.

## Scope

The vertex labeling follows the formal statement for A371396 and Conjecture 1 of Reyes, Dalfó and Fiol. This result concerns undirected chordal rings. The proof was merged upstream. The catalog recorded a separate problem-alignment check as pending.

## Compared declarations

- [`OMA.solution`](Development.lean)  
  For r at least two, the largest order of a chordal ring in the specified bipartite model at diameter 2r is 6r² − 2r.

## Sources and earlier formalizations

- Sarvesh Kapre. [Maximum order of chordal rings of even diameter](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/lts-a371396.md). Formalizes.
- [OEIS A371396](https://oeis.org/A371396). Background.
- Reyes, Dalfó, Fiol. [Chordal rings and mixed graphs, Conjecture 1](https://doi.org/10.3390/sym16091135). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/statements/oeis-a371396.lean). Left to Solve statement at the proof revision. Its proposition is reproduced explicitly, omitting the upstream placeholder proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/d17b81f69c7bc5a22d8056362fdc108cfaa0ef1e/proofs/oeis-a371396.lean). Sarvesh Kapre’s submitted proof, ported to the Lean module system.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a371396.lean). A later upstream version differs from the original. This comparison uses Sarvesh Kapre’s submitted proof against the pinned upstream statement.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
