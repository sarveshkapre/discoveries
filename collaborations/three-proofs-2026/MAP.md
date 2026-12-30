# What the papers prove

This guide connects the paper statements to the Lean files. The [audit](proofs/Audit.lean) prints the types and dependencies of 95 named declarations. The [transcript](logs/proof-replay.txt) gives those types in full. Additional checks in [Downstream.lean](checks/Downstream.lean) and [AlmostSquares.lean](checks/AlmostSquares.lean) use the results from outside the project modules.

## Powers and oscillations in Quet's recurrence

[Paper](papers/quet-oscillations.pdf) · [LaTeX](papers/quet-oscillations.tex) · [Original proof in PR 187](https://github.com/sarveshkapre/discoveries/pull/187) · [OEIS A094589](https://oeis.org/A094589)

Read [the question](https://math.stackexchange.com/questions/2394482/asymptotics-for-the-sequence-a094589) and [achille hui's 2017 answer](https://math.stackexchange.com/a/2397146) beside Figure 1. The first two power corrections and the numerical cusps were anticipated there. The previous archive proved the first correction. The new argument derives the powers to arbitrary order, locates the oscillations, measures their extremes and determines when a finite sum suffices.

### What “complete” means here

For $a_1=1$ and $a_{n+1}=a_n+\max\{a_j: j\ge1,\ a_j\le n\}$, set $F(n)=n^2/2-a_n$. Fix $r\ge0$. The coefficient $c_r$ is the nonzero limit of

$$
\frac{F(n)-\sum_{k<r}c_k n^{1+2^{-k-1}}}{n^{1+2^{-r-1}}}.
$$

The powers converge down to order $n$. Summing **all** of them converges absolutely for each $n$. The error after this sum, divided by $n$, is unbounded above and below. The positive and negative records through $N$ each equal

$$
\frac{\log\log N-\log\log\log N}{8\log 2}+O(1).
$$

To go below order $n$, keep the oscillating term $n\Omega$ of equation (10). The correction uses only values with indices at most $4\sqrt n$. Replacing the infinite sum by its first $J(n)$ terms still gives error $O(n(\log\log n/\log n)^{1/8})=o(n)$, where $J(n)$ is the least $j\ge0$ with $n\le 2^{j^2 2^j}$. Keeping the same correction but one fewer power makes every real number a possible limit of the normalized error, even on powers of two. Two fewer powers make its absolute value tend to infinity. The expansion stops at a quantified sublinear remainder. The formula for the correction uses a prefix and real integrals.

### How to check the proof in Lean

The namespace is `Quet`. Start with `Examples.from_recurrence` in [Downstream.lean](checks/Downstream.lean). It writes out the maximum, finite sum and exponents without assuming monotonicity or asymptotic bounds.

| Paper | Lean entry points | What to verify |
|---|---|---|
| Definition and Theorem 1 | [QuetRule](proofs/QuetRule.lean), [QuetResult](proofs/QuetResult.lean) | `FollowsRule` uses all positive indices. `satisfies_rule` proves existence and `FollowsRule.unique` proves equality at every positive index. `complete` combines the main conclusions. |
| Sections 3–4 | [QuetBlock](proofs/QuetBlock.lean), [QuetExpansion](proofs/QuetExpansion.lean), [QuetSeries](proofs/QuetSeries.lean) | `Block.transfer_identity` gives the exact single-block formula. `exponent` and `coeff` fix the signs for $F$. `expansion_of_rule` gives every fixed depth. `absolute_convergence` licenses the infinite sum. |
| Sections 5–10 | [QuetClock](proofs/QuetClock.lean), [QuetMeans](proofs/QuetMeans.lean), [QuetFine](proofs/QuetFine.lean), [QuetExtremes](proofs/QuetExtremes.lean) | `oscillation` retains two averaged contributions. `BothExtremes` bounds every earlier index and gives witnesses of both signs for every sufficiently large $N$. |
| Theorem 2 | [QuetRate](proofs/QuetRate.lean), [QuetTable](proofs/QuetTable.lean) | `rate_of_rule` proves the error estimate. `table_correct` and `prefix_expansion` allow arbitrary entries beyond the prefix. |
| Theorem 8 and Corollary 9 | [QuetCutoff](proofs/QuetCutoff.lean), [QuetBudget](proofs/QuetBudget.lean), [QuetPrecision](proofs/QuetPrecision.lean) | `Cut.criterion` and `Cut.transition` apply to moving truncation depths. `Cut.amplitude_product` gives the constant. `Cut.finite_rate` uses the exact evaluator for the prefix, uniformly in its chosen depths. |
| Theorem 10 | [QuetWindow](proofs/QuetWindow.lean), [QuetPrecision](proofs/QuetPrecision.lean) | `Cut.residual` is $B_h$. `Cut.trichotomy` proves all three conclusions for the same error. `Examples.lost_power` instantiates the middle case at $-3$ and zero. |
| Theorem 11 | [QuetJump](proofs/QuetJump.lean), [QuetDegree](proofs/QuetDegree.lean), [QuetNewton](proofs/QuetNewton.lean), [QuetAccess](proofs/QuetAccess.lean) | `Fast.jump_correct` and `Fast.jump_polynomial` justify interpolation. `Fast.value_of_rule` proves exact evaluation for all positive inputs at every depth. [Applications](proofs/Applications.lean) checks $a_{95}=4118$ and $J(10^{100})=5$ by kernel reduction. |

**Review boundary.** The bit-operation estimate in Corollary 12 is a written argument. [Modular calculations](logs/quet-modular.txt) test its implementation. The decimal values in the [oscillation](logs/quet-waves.txt), [cutoff](logs/quet-cutoff.txt) and [moving-depth](logs/quet-window.txt) logs use high precision without certified rounding. The largest constructed powers of two in the last log test only the power tail. The full error is tested separately through $2^{449}$. The [integer tests](logs/quet-integers.txt) use direct iteration, a second calculation at nested indices and two different jump depths.

## When five squares decide a packing

[Paper](papers/square-lists.pdf) · [LaTeX](papers/square-lists.tex) · [Original proof in PR 167](https://github.com/sarveshkapre/discoveries/pull/167) · [OEIS A226912](https://oeis.org/A226912)

The [five-square test](https://doi.org/10.1016/j.tcs.2012.07.035) was known for a list of exactly five. See also Badger's formulas for [up to seven](https://arxiv.org/abs/2610.22622) and [eight](https://arxiv.org/abs/2610.28504). [Buchwald and Scheithauer](https://doi.org/10.1111/itor.70295) give a $5/9$ guarantee with no side larger than $1/2$. Here a pair and a triple decide feasibility for **any finite number** of squares under the stated area bound. Only the integer stability boundary is claimed sharp. We do not determine the largest possible real area bound.

The namespace is `SquareLists`. Sides are positive and sorted in descending order. Only axis-parallel placements are allowed. Boundaries may touch.

| Paper | Lean entry points | What to verify |
|---|---|---|
| Theorems 1 and 5 | [SquareContinuum](proofs/SquareContinuum.lean), [SquareFive](proofs/SquareFive.lean), [SquareShelves](proofs/SquareShelves.lean) | `ContinuousPacking.criterion` assumes area at most $14/25$ on side one. The tests are $s_1+s_2\le1$ and $s_3+s_4+s_5\le1$. An incomplete group imposes no test. `five_test` supplies the integer placement criterion used in the limiting argument. |
| Theorem 2 | [A226912](proofs/A226912.lean), [SquareBand](proofs/SquareBand.lean), [SquareTiling](proofs/SquareTiling.lean), [Applications](proofs/Applications.lean) | `Grid.count_full` connects complete grid tilings to the nonunit lists. `Grid.tiling_stability` and `Grid.tiling_sharp` give the first loss at $D_0=\lceil n^2/2\rceil-2$ for $n\ge7$. `Grid.tiling_jump` gives one lost list for $n\ge12$. |
| Theorem 3 | [SquareBand](proofs/SquareBand.lean), [SquareLoss](proofs/SquareLoss.lean), [SquareThreshold](proofs/SquareThreshold.lean) | `parity_profile` and `broad_profile` count losses. `second_jump` gives the pair formula through the second threshold, with one extra list at the threshold, for $n\ge360$. `early_profile` gives the next $2\lceil n/3\rceil$ steps for $n\ge510$. |

**Review boundary.** A size list counts once even if it has multiple placements. The generating function for the unrestricted count follows by multiplying geometric series in the paper. [The lattice tests](logs/squares.txt) check actual coordinates, parity counts, the two thresholds and the side-419 example. [The skyline calculation](checks/tables.py) independently counts every tiling list for sides 1 through 13, including the double loss on side 8.

## The cost of winning balanced districts

[Paper](papers/balanced-districts.pdf) · [LaTeX](papers/balanced-districts.tex) · [PR 165](https://github.com/sarveshkapre/discoveries/pull/165) · [PR 166](https://github.com/sarveshkapre/discoveries/pull/166)

Pontus von Brömssen supplied the [estimate](https://oeis.org/A380377), [fixed-count strategy](https://oeis.org/A380378) and [43 values with the proposed last case](https://oeis.org/A380383). The numerical list already existed. The proof accounts for every electorate, including the unbounded tail. The product formula also relates the error to a restricted version of [Chan's almost-squares problem](https://doi.org/10.4064/aa121-3-2).

The namespace is `LastEven`. Every voter chooses one of two parties. Nonempty districts differ in size by at most one. The winner must take strictly more districts than the other party. A tied district contributes to neither party.

| Paper | Lean entry points | What to verify |
|---|---|---|
| Sections 1–3 and 5 | [BalancedElections](proofs/BalancedElections.lean), [A380377](proofs/A380377.lean), [A380383](proofs/A380383.lean) | `feasible_iff` and `same_minimum` identify the two starting models. `envelope` and `equality_iff` give the lower bound and all contacts. `upper` and `cost_limit` give the limit $\sqrt2/4$ after centering at $n/4$ and dividing by $\sqrt n$. |
| Sections 4 and 8 | [OddOptimum](proofs/OddOptimum.lean), [ElectionSearch](proofs/ElectionSearch.lean) | `odd_optimum` gives an odd minimizing count. `all_product_minimum` and `step_cost` give the unrestricted minimum and successive differences. `price` and `search_window` reduce the search. `Search.votes_optimal` proves correctness for every $n\ge1$. |
| Sections 6–7 | [A380383](proofs/A380383.lean), [ElectionRows](proofs/ElectionRows.lean), [EvenList](proofs/EvenList.lean) | `maximum` excludes all sizes after 342. `Fixed.minimum` handles any prescribed count. `Fixed.classification` and `Fixed.count_even` prove exact membership and size. |
| Sections 8–9 | [AlmostSquares](checks/AlmostSquares.lean), [BalancedElections](proofs/BalancedElections.lean), [Applications](proofs/Applications.lean) | `Products.comparison` proves equation (9). `Products.transfer` turns a bound on the surplus into a nearby product and gives the reverse bound with factor six. `count_near` and `sixth_root` establish the lower excursions. |

**Review boundary.** The maximum surplus is bounded above at scale $n^{1/4}$ and reaches at least $n^{1/6}/6$ infinitely often. Its sharp order remains undetermined. The short search counts candidates, with integer square root treated as one operation. [Additional calculations](logs/elections.txt) check the interval certificate, compare different minimization methods and test large inputs.

## External data for replication

[The table comparison](logs/tables.txt) used these four plain-text files and the 43 entries of [A380383](https://oeis.org/A380383). The script stores normalized hashes so that the calculations can be checked offline without redistributing the tables.

| Public source | Coverage |
|---|---|
| [A094589 by Michael De Vlieger](https://oeis.org/A094589/b094589.txt) | 10,000 terms |
| [A226912 by Alois P. Heinz](https://oeis.org/A226912/b226912.txt) | 819 entries in rows 1–13 |
| [A380377 by Pontus von Brömssen](https://oeis.org/A380377/b380377.txt) | 10,000 terms |
| [A380378 by Pontus von Brömssen](https://oeis.org/A380378/b380378.txt) | 5,050 entries in rows 1–100 |

The bylines in this table credit the data compilers. A match checks indexing, conventions and examples. The proofs cover the infinite claims. The literature comparison is provisional and should be refreshed before any submission.
