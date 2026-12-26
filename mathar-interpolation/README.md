# Mathar’s recurrence and the consecutive ratio for Kimberling’s interpolation sequence

Starting from the Lagrange interpolation data for A394578, the proof verifies a four-term recurrence, a signed Catalan expression and a consecutive ratio tending to four.

## Scope

A separate formal verification of results given by Stephen Lamb. TruReTuring also reported an earlier Lean candidate for the recurrence. The proof does not claim priority for the formulas or their formalization.

## Compared declarations

- [`InterpolationRecurrence.mathar_recurrence`](InterpolationRecurrence.lean)  
  Mathar’s four-term recurrence holds at every index from three onward.
- [`InterpolationRecurrence.term_succ_eq`](InterpolationRecurrence.lean)  
  The interpolated value is twice a power of four minus a signed Catalan number.
- [`InterpolationRecurrence.ratio_tendsto_four`](InterpolationRecurrence.lean)  
  The ratio of consecutive terms tends to four.

## Sources and earlier formalizations

- Sarvesh Kapre. [Verifying Mathar’s recurrence for Kimberling’s interpolation sequence](https://github.com/sarveshkapre/discoveries/blob/6c91e40c30054681b2c299cf244191f2e2c6c67d/solves/mathar-interpolation/paper.pdf). Formalizes.
- [OEIS A394578](https://oeis.org/A394578). Background.
- Stephen Lamb. [Earlier proof of the interpolation formulas](https://doi.org/10.5281/zenodo.23282934). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/6c91e40c30054681b2c299cf244191f2e2c6c67d/solves/mathar-interpolation). The public Lean sources adapted here to separate the statements and proofs for Lean 4.36.0.
- [Earlier Lean work](https://github.com/the-omega-institute/trureturing/issues/24071#issuecomment-6516414455). TruReTuring reported a Lean candidate for the recurrence.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/19668). agchua refuted the proposed ratio of one quarter.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematics, wrote the Lean proofs and helped prepare the exposition and the port. The source development identifies the work of earlier contributors.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
