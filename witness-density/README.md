# The exact exponential rate of witness density in a strip

A finite walk with steps of size one stays in an integer strip of width at most k + 3. The least exponential base in the bound U ≤ C rᵏ E is 5/3, where U counts rises and E counts unwitnessed rises. The same sharp base holds for closed walks and for any prescribed minimum length depending on k. Equivalently, the optimal unwitnessed fraction decays with exponential base 3/5.

## Statement and argument

Index steps by their departure times. A rise at time t is witnessed when there is an s < t with u(t) = u(s) + 1 and the sum of u(i) − u(s) over s ≤ i < t equals −1. A rise counts at most once. The walk has increments ±1, and both endpoints lie in the strip.

1. [Strip.strip_upper](Rate.lean) proves U ≤ 5(5/3)ᵏ E. The witness condition forces two successive rises at particular heights. Assigning credit to these rises yields nonnegative weighted prefix sums, which give the estimate after summing across heights.
2. [Strip.Build.realize](Lower.lean) constructs a closed walk longer than any specified threshold t. Its counts satisfy m 5ᵏ E ≤ (m+1) 3ᵏ U for every chosen natural m. A positive length and closure imply U > 0. Taking arbitrarily large positive m removes the initial overhead of AFTD’s neutral words.
3. [Strip.sharp](Rate.lean) takes an arbitrary threshold function and a flag for closure. It proves that 5/3 is the least nonnegative r for which one positive C works at every width. Any smaller base contradicts the closed examples at sufficiently large k.

For walks with U > 0 the infimum of E/U lies between (3/5)ᵏ/5 and (3/5)ᵏ. Taking k-th roots and letting k tend to infinity gives 3/5.

The three compared statements are the universal bound, the construction and the least admissible base. The infimum and its root limit are consequences derived in the paper. The exact infimum at each width and Chardine’s unrestricted witness–descent conjecture remain open here.

## Provenance

- [The exact exponential rate of witness density in a strip](https://github.com/sarveshkapre/discoveries/blob/1d74da6e29494ff13c14a8e352520304b138392d/solves/witness-density/paper.pdf). Sarvesh Kapre. Preprint v1, 13 December 2026, sharp rate and matching bounds.
- [Recamán’s sequence at high altitude](https://arxiv.org/abs/2612.03291v1). Clément Chardine. Section 7 and Conjecture 7.3.
- [Balanced sign walks in strips of width h+3 achieve witness density at least 1 − (2/3)^h](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/). AFTD. Sections 4 and 5, neutral words, predicted factor and open question.
- [Fibonacci bound for unwitnessed rises in a strip](https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/). AFTD. Earlier estimate for all walks in a strip.

- [Related formalization](https://github.com/sarveshkapre/discoveries/tree/1d74da6e29494ff13c14a8e352520304b138392d/solves/witness-density). The earlier Lean 4.33.1 development supplies the definitions and proofs. This port separates the statements from their proofs and updates the modules for Lean 4.36.
- [Related formalization](https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/). AFTD records an earlier formal bound. This proof uses its own weighted counting argument and imports no AFTD code.

## Authorship and verification

OpenAI Codex developed the mathematical arguments, wrote the Lean proofs, drafted the text and prepared the Lean 4.36 port. Sarvesh Kapre directed the research and selected the result for submission. The construction and the suggested factor 3/5 come from AFTD. Codex refined its analysis and developed the universal bound. Codex checked the statement against the source, compared the separately elaborated declarations and replayed the proofs locally. This submission makes no claim of external peer review or historical priority.

[Challenge.lean](Challenge.lean) states the three claims using only Mathlib imports. Its three intentional proof holes delimit the statements for Comparator. [Solution.lean](Solution.lean) imports the proofs and prints their axioms. The permitted axioms are propositional extensionality, classical choice and quotient soundness. See [comparator.json](comparator.json) for the exact list of names and [formalization.yaml](formalization.yaml) for the metadata.

To compile with the pinned Lean 4.36.0 and Mathlib versions, run these commands in this directory. The build alone does not run the Palomar checks.

```sh
lake exe cache get
lake build
```
