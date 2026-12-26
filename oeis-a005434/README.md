# Two exact residue classes for binary autocorrelation counts

For basic period p at least three, j equal to one or two, and nonnegative k, the number of autocorrelations of length p + (p − j) + kp with basic period p equals the unrestricted count at length p − j. Extension by one period is described by an injective transformation of period sets.

## Scope

The two residue classes use earlier arguments by Brean0. The general inequality remains open.

This is an unconditional extract of the basic-period argument. Rowland’s global inequality is outside the result. It credits @Brean0’s prior counting and realization arguments and the earlier period-set literature.

## Compared declarations

- [`OMA.R_oeis_a005434_R2.residue_families`](Residues.lean)  
  The period-set lift is injective and maps the stated fibers onto one another. In the two residue classes this determines the count exactly.

## Sources and earlier formalizations

- Eric Rowland. [OEIS A005434](https://oeis.org/A005434). Formalizes.
- Rivals, Rahmann. [Period sets and primitive words](https://doi.org/10.1016/S0097-3165(03)00123-7). Background.
- Carpi, de Luca. [Period sets and primitive words](https://doi.org/10.1051/ita:2002005). Background.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/statements/oeis-a005434.lean). The formal question is by @Dugongue. The comparison selects the residue counts from the proof before either conditional tail hypothesis is used.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/191500). The underlying submission by Sarvesh Kapre. The comparison selects the results stated here and makes no assumption of acceptance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/a9baad49085c2a7eca76fe9f9acfb5d677b1e9d0/reductions/oeis-a005434.R2.lean). Source of the Lean declarations in oeis-a005434.R2.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/141095). Earlier binary realization and counting arguments by @Brean0.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
