# Exact thresholds for common intersections in union-closed families

Sunidhi Ashtekar and Sarvesh Kapre · [Preprint and original proof](https://github.com/sarveshkapre/discoveries/tree/62b61893a42ef1131c7c2f5ce778c811313eaf9d/collaborations/panurge-union-thresholds)

How many sets of size at least k in a union-closed family force six having k common points? For k = 2, the answer is thirteen. For every k ≥ 0 it is (k² + 5k)/2 + 6.

The declaration `panurge_main` gives the least threshold for c = 2^d + u + 1 for all sufficiently large k, where d ≥ 2 and 0 ≤ u < d. It equals the sum of binomial(k + d, i) from i = 0 through d, plus u + 1. The d = 2 case holds for every k. The definition `forcesCommon` quantifies over finite families of finite subsets of the naturals and requires distinct members. See the preprint for attribution, the reduction to finite families and the separate equality observation.

A truncated Boolean family with u successive extensions proves sharpness. For the upper bound, compress the columns and count minimal generators. A missing-pair graph controls the six-member case. For higher ranks, bounds on the number of extensions of a face first concentrate and then eliminate the excess. The last sections of Solution.lean assemble these bounds and exhibit a sufficient cutoff.

With Lean 4.36.0 and the pinned Mathlib, build with `lake build`. The two modules are elaborated separately. Challenge.lean has the intentional placeholder for statement comparison. Solution.lean contains the complete proof. The local type comparison and kernel replay passed. Only propext, Classical.choice and Quot.sound occur in the axiom report. These checks are separate from the registry's review.

OpenAI Codex developed the argument, wrote the formalization and drafted the paper under Kapre’s direction, following Ashtekar’s earlier reduction. The code is licensed under Apache 2.0.
