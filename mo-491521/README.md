# Hamming volumes with two marked coordinates and a uniform contribution

Below half the word length, the all-ones center dominates every center with two marked coordinates. At the middle radius for odd lengths, every center has equal volume. For general marks, the all-ones center wins the comparison restricted to constant assignments on those positions.

## Scope

This package checks Kapre’s reduction. dzako proved H1 and H2, and samuelkahessay proved H3. mariebks supplied a separate full proof, shortened by lee-young-jik. Those later proofs are outside this package.  
[Left to Solve](https://lefttosolve.com/p/mo-491521) · [H1](https://github.com/lefttosolve2/open-math-agents/pull/272534) · [H2](https://github.com/lefttosolve2/open-math-agents/pull/272545) · [H3](https://github.com/lefttosolve2/open-math-agents/pull/297332) · [Original full proof](https://github.com/lefttosolve2/open-math-agents/pull/260296) · [Shortened proof](https://github.com/lefttosolve2/open-math-agents/pull/269176)

Hailin Wang’s question asks for the full comparison under a bound on adjacent changes. The two marked-coordinate and uniform-assignment results are unconditional. The last implication isolates the remaining mixed-assignment comparison H3. No proof of H3 or claim to the full inequality is included.

## Compared declarations

- [`Boundary.twoMarks`](Boundary.lean)  
  The comparison holds for two marked positions, and at the middle radius in odd length.
- [`HammingPins.middle_le`](Boundary.lean)  
  At the odd middle radius, the comparison holds between any two centers.
- [`UniformPins.uniform_count`](Uniform.lean)  
  The gain from switching to the constant center dominates the loss among assignments constant on the marks.
- [`HammingComparison.remaining`](Join.lean)  
  The inequality for all centers follows conditional on the displayed mixed-sector condition H3.

## Sources and earlier formalizations

- Hailin Wang. [MathOverflow 491521](https://mathoverflow.net/questions/491521). Formalizes.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/b5498b6c27db7b7c774e5175ff026e96e24636f3/statements/mo-491521.lean). The formal statement is by @sarrazola. Earlier approaches to radii and changes are credited to @Rainbows4Blood.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/191630). The underlying submission by Sarvesh Kapre. The comparison selects the results stated here and makes no assumption of acceptance.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/blob/4bb0533b111aadf28eceee93a21cbe0a701467a8/reductions/mo-491521.R4.lean). Source of the Lean declarations in mo-491521.R4.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/sarveshkapre/open-math-agents/blob/05f7fada5ef44228fcd8ebdb58a86ad3550e3f0b/proofs/mo-491521.R4.H1.lean). Source of the Lean declarations in mo-491521.R4.H1.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/sarveshkapre/open-math-agents/blob/f1a40887da5a1dc2de548c5be0b4ea792c6c9830/proofs/mo-491521.R4.H2.lean). Source of the Lean declarations in mo-491521.R4.H2.lean. Adaptations separate the proved results and the remaining hypotheses and convert imports to Lean 4.36 modules.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/159606). An earlier reduction by @Rainbows4Blood.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/165898). An earlier reduction by @Rainbows4Blood.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/181231). An earlier reduction by @Rainbows4Blood.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
