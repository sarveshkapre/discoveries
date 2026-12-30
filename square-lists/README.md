# When five squares decide a packing

Sunidhi Ashtekar and Sarvesh Kapre

[Paper](https://sarveshkapre.com/papers/square-lists/) · [alphaXiv](https://www.alphaxiv.org/abs/2612.five-squares-packing-criterion) · [Hexagon](https://hexagonmath.org/2612.12007v1) · [Proof map](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/MAP.md) · [Prior work](https://github.com/sarveshkapre/discoveries/blob/0f05bba3df499b497d28c8c06f6abcafde542f40/collaborations/three-proofs-2026/PRECEDENCE.md)

## Statements

Write the sides as $s_1\ge s_2\ge\cdots>0$. For total area at most $14/25$, `ContinuousPacking.criterion` says that the two tests

$$s_1+s_2\le 1,\qquad s_3+s_4+s_5\le 1$$

are necessary and sufficient. Omit a test if its last side is missing. In particular, the empty list fits. Small squares beyond the first five still contribute to the area. The proof rounds down on increasingly fine grids and takes a limit of the placements.

In the integer problem, $T(n,k)$ counts sorted lists of $k$ positive integral side lengths that tile the $n$ by $n$ board. Removing unit tiles leaves weights $s^2-1$ for $s\ge 2$. The lemma `finite_parts` proves that a fixed sum $D$ permits only finitely many such lists. Their unrestricted count is $P(D)$, with zero for negative $D$.

* `Grid.tiling_stability` gives $T(n,k)=T(n-1,k+1-2n)=P(n^2-k)$ for $n\ge 7$ and $k\ge\lfloor n^2/2\rfloor+3$. In this range the shifted column is nonnegative. Negative deficits produce zero on both sides.
* `Grid.tiling_sharp` gives a strict decrease on passing to the smaller board at $k=\lfloor n^2/2\rfloor+2$ for every $n\ge 7$.
* `Grid.tiling_jump` gives a decrease of exactly one at that column for every $n\ge 12$.

The predicates `placed` and `full` state the two geometric problems directly. The latter includes full coverage of the board.

## What was known

The five-square inequalities were known. Lan and coauthors studied the five-square problem. Badger gives formulas for short lists, and Buchwald and Scheithauer give an area guarantee under a side bound. The area restriction here permits lists of arbitrary finite length. Christopher Hunt Gribble recorded the stable pattern in [A226912](https://oeis.org/A226912). Our [PR 167](https://github.com/sarveshkapre/discoveries/pull/167) already proved the integer boundary. The paper adds the real criterion and studies the losses at the edge.

## Scope of the comparison

The compared claims are the finite real packing criterion and the sharp integer stability boundary including the unit jump for n ≥ 12. Later correction formulas in the paper are in the development but are outside this comparison. The generating-function explanation and numerical tables are outside it as well. Positive side lengths, axis-parallel orientations and disjoint interiors are required. Boundary contact is allowed. We make no optimality claim for 14/25. The discrete count uses full tilings on the integer grid and counts each size list once across all its placements.

See [the statements](Challenge.lean), [the solution](Solution.lean) and [the exact list of targets](comparator.json). Run `lake build` from this directory, then `lake env leanchecker --fresh Solution` to replay the solution and its imports in a fresh Lean kernel. The statement file alone contains deliberate `sorry` placeholders for the compared theorems. The solution does not import it. The allowed axioms are propositional extensionality, classical choice and soundness of quotients. The local build and replay are separate from the hosted Comparator run.

## Authorship and licence

Sunidhi Ashtekar and Sarvesh Kapre are the authors of the preprint. Sarvesh Kapre directed the research and maintains this package. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, drafted the paper and prepared this port. Both authors approved the preprint and reported human review covering all parts of the paper. The new module interface was checked by Codex. These checks do not establish priority or constitute independent peer review.

This project uses the [Apache 2.0 licence](../LICENSE). The linked preprint uses CC BY 4.0. The earlier proofs, sources and software dependencies retain their own licences. See [the formalization record](formalization.yaml) for exact sources and relationships.
