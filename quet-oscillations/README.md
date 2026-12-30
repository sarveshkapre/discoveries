# Powers and oscillations in Quet's recurrence

Sunidhi Ashtekar and Sarvesh Kapre

[Paper](https://sarveshkapre.com/papers/quet-oscillations/) · [alphaXiv](https://www.alphaxiv.org/abs/2612.quet-recurrence-powers-oscillations) · [Hexagon](https://hexagonmath.org/2612.12005v1) · [Proof map](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/MAP.md) · [Prior work](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/PRECEDENCE.md)

## Statements

Start at $b_1=1$ and add the largest sequence value at most $n$ to obtain $b_{n+1}$ from $b_n$. Let $F(n)=n^2/2-b_n$. All three statements apply to any sequence satisfying this rule.

* **Powers and records.** In `powers_and_records` the first power is $n^{3/2}$ and its coefficient is $\sqrt 2/3$. After subtracting the first $r$ terms, division by $n^{1+2^{-r-1}}$ gives a limit with sign $(-1)^r$. Write $S(n)$ for the absolutely convergent sum of all the powers and $E(n)=(F(n)-S(n))/n$. Both $\max_{1\le i\le N} E(i)$ and $\max_{1\le i\le N} -E(i)$ differ from $(\log\log N-\log\log\log N)/(8\log 2)$ by a bounded amount. The witnesses may differ.
* **Recovering the oscillation.** `prefix_expansion` builds a correction from the intervals between consecutive sequence values. A centered quadratic arc records the position in each interval. The formula evaluates those arcs at successive square roots and retains two weighted means near the stopping scale. Subtracting $n$ times this correction from $F(n)-S(n)$ leaves error bounded by a constant times $n(\log\log n/\log n)^{1/8}$ for all sufficiently large $n$. The constant works for every completion of the prefix.
* **Losing a power.** In `Cut.prefix_trichotomy` set $J$ to the least nonnegative integer with $n\le 2^{J^2 2^J}$. Substitute the first $J$, $J-1$ or $J-2$ powers for $S(n)$ above and keep the same correction. After division by $n$ the first error tends to zero. The second approaches each prescribed real number along a sequence $2^{l_i}$ with strictly increasing $l_i$. The third tends to infinity in magnitude.

[QuetBridge.lean](QuetBridge.lean) applies the prefix identity to the oscillation function, including along the selected subsequences. [Solution.lean](Solution.lean) checks the coefficient recursion, averages and cutoff against the definitions of the statement.

## What was known

Leroy Quet supplied the rule. In 2017 achille hui anticipated the first two powers and observed the cusps. Our earlier Lean proof in [PR 187](https://github.com/sarveshkapre/discoveries/pull/187) gave the first correction with an error bound. This project continues from that proof to arbitrary order and the oscillations below the series.

## Scope of the comparison

The comparison covers all fixed orders and the signed record laws, the uniform prefix bound, and the three truncations using the same prefix correction. It does not separately compare the general transition law for arbitrary depths, its infinite-product constant, or the implementation costs of computing the prefix. The rule starts at index one and ignores the value at zero. The table may contain arbitrary entries beyond 4√n. Lower truncation depths use natural subtraction, immaterial in these limits. We make no claim of optimality over other kinds of approximants.

See [the statements](Challenge.lean), [the solution](Solution.lean) and [the exact list of targets](comparator.json). Run `lake build` from this directory, then `lake env leanchecker --fresh Solution` to replay the solution and its imports in a fresh Lean kernel. The statement file alone contains deliberate `sorry` placeholders for the compared theorems. The solution does not import it. The allowed axioms are propositional extensionality, classical choice and soundness of quotients. The local build and replay are separate from the hosted Comparator run.

## Authorship and licence

Sunidhi Ashtekar and Sarvesh Kapre are the authors of the preprint. Sarvesh Kapre directed the research and maintains this package. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, drafted the paper and prepared this port. Both authors approved the preprint and reported human review covering all parts of the paper. The new module interface was checked by Codex. These checks do not establish priority or constitute independent peer review.

This project uses the [Apache 2.0 licence](../LICENSE). The linked preprint uses CC BY 4.0. The earlier proofs, sources and software dependencies retain their own licences. See [the formalization record](formalization.yaml) for exact sources and relationships.
