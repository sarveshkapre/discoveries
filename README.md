# Discoveries

Mathematical proofs, counterexamples, exact bounds and cryptographic research by Sarvesh Kapre, developed with AI assistance. The links beside each result lead to the manuscript, formal proof, computation or original submission.

[Literature review](PRIORITY.md) · [Preprints on alphaXiv](ALPHAXIV.md) · [Research papers](https://sarveshkapre.com/papers/)

<!-- literature-review -->
Of 168 cases, 141 had no earlier match in the sources checked. We found 20 earlier solutions and 2 direct consequences of earlier work. Priority remains unclear in 5 cases. The 141 include 92 conjectures proved and 23 disproved across 112 problems, plus 29 other findings. A search cannot establish priority.
<!-- /literature-review -->

## 1. Mathematical proofs and counterexamples

- **Factorial trailing zeros.** The 58th term of [A218976](https://oeis.org/A218976) is 533,792,964,192,497. It leaves remainder two modulo five, the first exception after the fifth term. [Proof and 58 witnesses](solves/oeis-a218976/) · [Verifier](solves/oeis-a218976/check.cpp)
- **Signed greedy sequences.** One rule with coefficient sum one produces gaps of 50, 250, 1,250 and every subsequent fivefold multiple. This disproves Thanh’s Conjecture 1.20. The [proofs and computations](solves/signed-greedy/README.md) also give the exact least period for the pairs in Conjecture 6.11.
- **Uniform attachment.** [Fluctuations of the largest common subtree](solves/tree-fluctuations/paper.pdf) rules out convergence to a constant for the best match divided by its mean. [Lean proof](solves/tree-fluctuations/Variation.lean) · [A three-vertex example](solves/tree-fluctuations/README.md)
- **Uniform attachment.** [Matching branches by size](solves/ranked-branches/paper.pdf) answers the question of Bäumler et al. A common rooted subtree reaches n^0.92 with high probability. [Lean proof](solves/ranked-branches/Ranked.lean) · [Where three swaps help](solves/ranked-branches/README.md)
- **Three cubed trinomials.** For one strict ordering of the 30 powers, [at most 27 positive roots](solves/three-trinomial-cubes/orderings/remaining-sector.md) occur for 3 < T ≤ 13.1. At T = 150000, [four proposed tests fail together](solves/three-trinomial-cubes/orderings/four-test-counterexample.md), but a fifth works. Attainability of 28 remains open.

- **Recamán’s sequence.** Forced moves in Chardine’s game give limsup a(N)/N² ≤ 1/38. Subquadratic growth remains open. [Preprint](solves/recaman-nineteen/paper.pdf) · [Lean and compiler assumption](solves/recaman-nineteen/README.md) · [Earlier 1/22 bound](solves/witnessed-rise-bound/)
- **Nested cycle cuts.** The supremum over finite nested rules lies strictly between 0.75884161491553714523 and 0.75884161491553714524. It is irrational. [Moschovakos](https://arxiv.org/abs/2612.26328) later determined the unrestricted optimum. [Lean](solves/nested-cutoff-limit/README.md)
- **One-round upper bound.** The optimal cut fraction is below 0.761202830149. A separate reflection bound constrains any rule beating 0.758841614915536. [Upper bound](solves/cycle-variation/StrictGap.lean) · [Reflection](solves/cycle-variation/Twist.lean)
- **Ternary discrepancy.** One word meets Tokushige’s strict target on rows 1, 2 and 24 onward for every shift. Rows 3 to 23 remain outside the guarantee. [Lean](solves/ternary-radii/Uniform.lean)
- **Witness reuse.** For Chardine’s inequality, the proof covers witnesses within 38 steps or windows needing at most three earlier starts. Any counterexample needs at least 52 steps. [Lean and finite checks](solves/witness-reuse/README.md)
- **Unordered factorizations.** Under a square-divisor condition, the absolute Möbius value has just two possibilities. In a separate bound, four classes of terms cost at most 3445/4608 of the output weight. [Two-value law](solves/word-band/README.md) · [Column bound](solves/reverse-columns/README.md)

- **Witness density in a strip.** The smallest possible fraction of unwitnessed rises decays with exponential base 3/5 as the strip widens. This answers AFTD’s rate question. Chardine’s conjecture remains open. [Preprint](solves/witness-density/paper.pdf) · [Lean proofs and verification](solves/witness-density/) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&version=1)
- **One-round cycle coloring.** A rule using 24 random bits per vertex cuts more than 0.758841614915536 of the edges in expectation. A seven-bit example beats the exact supremum for the centered family. The unrestricted problem remains open. [Partial-result preprint](solves/nested-cycle-cuts/paper.pdf) · [Lean proofs and verification](solves/nested-cycle-cuts/) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000169&version=1)
- **Colored partitions.** Proved all six parts of Ulas–Żmija Conjecture 6.6 for positive color counts, with positive indices in part (5). Four-ary partition valuations are unbounded exactly when the color count is 6 modulo 8. [Preprint](https://hexagonmath.org/2612.00392v1) · [Lean proof](solves/colored-partition-valuations/proof/UlasZmijaConjecture66.lean)
- **A 1,023-color counterexample.** Disproved Ulas–Żmija Conjecture 6.5. At this single color count, every finite odd-part valuation from 12 onward occurs infinitely often. [Paper](solves/colored-partition-valuations/paper.pdf) · [Lean proof](solves/colored-partition-valuations/proof/UlasZmijaConjecture65.lean)
- **Exact divisibility formulas.** Proved Gawron–Miska–Ulas Conjecture 5.5 and extended the formula to every positive even color count. Earlier examples already refuted 5.6. The [seven-color formula](PRIORITY.md#gmulas-5-6) gives failures at scales 5, 6, 7 and 9 for every odd index. [Preprint](https://hexagonmath.org/2612.00355v1) · [Lean proofs](solves/exact-dilation-valuations/proof/Solution.lean)
- **Binary words.** Proved that consecutive counts in OEIS A297789 have no limiting ratio and every term after the fourth is odd. The ratio proof uses Li-yao Xia’s earlier dyadic identity. [Paper](solves/initial-permutable-words/paper.pdf) · [Lean proofs](solves/initial-permutable-words/proof/Solution.lean)
- **Eight positive roots.** Proved that a nonzero polynomial $1+fg$ has at most eight distinct positive roots when each factor has at most three terms. Hedanbaomi’s earlier construction attains eight. [Paper](solves/eight-positive-roots/paper.pdf) · [Lean proof](solves/eight-positive-roots/proof/Solution.lean) · [Construction](https://github.com/open-goat/pequalnp-proofs/pull/13871)
- **Sums of cubed trinomials.** Gave an upper bound of 28 positive roots, counted with multiplicity, and excluded 28 for all 645,325,076 support triples through normalized exponent span 24. The exact maximum remains open. [Lean submission](https://github.com/user-attachments/files/35562213/nathannt-question-3-lean-proof.zip) · [Independent computation](https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-20008107)
- **Trihexagonal tilings.** Verified in Lean that 23 tiles can enclose 31, exceeding Exley’s proposed maximum of 29. [Triviality had the same counts and Xu later proved optimality](PRIORITY.md#a395802-trihexagonal-shell). [Construction](solves/trihexagonal-shell/enclosure.svg) · [Lean proof](solves/trihexagonal-shell/Shell.lean)
- **Factorization posets.** Verified [andrheabacor’s earlier counterexample](PRIORITY.md#factorization-poset-sign) to Mirzavaziri and Yaqubi’s sign rule at $93{,}312=2^7 3^6$. The Möbius value is −57 where the conjecture predicts a nonnegative value. Lean checked all 1,752 factorizations. [Paper](solves/factorization-poset-sign/paper.pdf) · [Lean certificate](solves/factorization-poset-sign/MobiusResult.lean)
- **Duchon lattice paths.** Disproved Bala’s iterated supercongruence. At indices 1 and 7, the second transformed sequence differs by 2 modulo 7, despite predicted agreement modulo 343. [Paper](solves/iterated-duchon-transform/paper.pdf) · [Lean proof](solves/iterated-duchon-transform/DuchonIteration.lean) · [Independent calculation](solves/iterated-duchon-transform/verify.py)
- **Cubic graph coloring.** Of 8,800 graph instances, 8,798 have four-color witnesses. The other two both represent $GP(7,2)$, which admits no 2-homogeneous coloring with any palette. The unrestricted Lužar–Soták conjecture remains open. [Census and witnesses](https://github.com/sarveshkapre/math-frontier/blob/42e00fe53cf3fe913a68736a12aa50dd92101227/problems/luzar-sotak-conjecture/RESULTS.txt)
- **An infinite family of tile enclosures.** For every integer $r\ge1$, a shell of $12r+11$ tiles encloses $9r^2+15r+7$. Its shell-to-square-root-of-area ratio tends to 4, ruling out the proposed asymptotic constant $\sqrt{18}$. [yiliya6’s earlier family](PRIORITY.md#a395802-trihexagonal-shell) agrees after reindexing. [Paper](solves/trihexagonal-shell/paper.pdf) · [Finite checks](solves/trihexagonal-shell/check_shell.py)
- **Prime-power partitions.** The base-four classification settles boundedness and binary automaticity in that base. A written valuation formula covers additional prime-power parameters in Ulas–Żmija Problem 6.7. The general problem remains open. [Scope](https://github.com/sarveshkapre/colored-partition-valuations/blob/92ae5fc3725cd80e9bdbdf3c37fcb40499331940/README.md) · [Paper](solves/colored-partition-valuations/paper.pdf)
- **Root bounds beyond the finite search.** Three strict orderings of the 30 expanded powers force at most 27 positive roots at any exponent span. For a separate fixed signed support, six distinct positive roots are attainable and at most 26 are possible. [Ordering proofs](solves/three-trinomial-cubes/orderings/) · [Fixed-support bounds](https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-19991257)
- **Multiplicity for cubed binomials.** Two computations bound positive-root multiplicity by seven through normalized exponent span 64 for nonzero sums of three binomial cubes. Maxkieff’s example attains seven. Larger spans remain open. [Computation](https://github.com/sarveshkapre/pequalnp-proofs/tree/6623f56f248065441749a430db1da34eaeed3170/notes/sparse-cube-span-64) · [Earlier example](https://github.com/open-goat/pequalnp-proofs/discussions/21999)
- **Generalized Petersen graphs.** For $n\ge5$, $GP(n,2)$ needs three colors for a 2-homogeneous coloring when $3\mid n$, and four otherwise, except for the impossible case $n=7$. Priority is unresolved. [Argument](https://github.com/sarveshkapre/math-frontier/blob/42e00fe53cf3fe913a68736a12aa50dd92101227/problems/luzar-sotak-conjecture/theory/gp_n_2_classification.md) · [Certificates](https://github.com/sarveshkapre/math-frontier/blob/42e00fe53cf3fe913a68736a12aa50dd92101227/problems/luzar-sotak-conjecture/verify_theorems.py)
- **Reducing cubic graph fragments.** Replacing a particular two-edge-attached fragment by a smaller one preserves 2-homogeneous colorability and four-colorability while removing four vertices. A boundary recoloring argument explains why this works with up to five colors. [Proof and witnesses](solves/two-pole-boundary/) · [Workshop question](https://arxiv.org/html/2511.02892v1#S5)
- **Two limits of coefficient tests.** For one signed trinomial pattern, all 108 eligible within-cube inequalities can hold even though cross-cube constraints exclude 28 roots. A second pattern defeats tests that consider just one mixed binomial pair at a time. [Exact witnesses and proof](solves/three-trinomial-cubes/)
- **Finite-field subspaces.** Adapting arguments of Borisov and Meir, reduced the universal splitting-subspace classification to two claims. The submission reports finite checks for 23 binary-field parameter pairs. [Formal reduction](https://github.com/lefttosolve2/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/reductions/mo-230767.R1.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/191713)
- **Hamming balls.** All three steps of [my reduction](https://github.com/lefttosolve2/open-math-agents/pull/191630) are proved. dzako proved the first two and samuelkahessay the third. Left to Solve accepted a separate proof by mariebks, shortened by lee-young-jik. Statement and novelty review is pending. [Steps and proofs](catalog/records/lts-mo-491521.md)
- **Channel graphs.** [My embedding](https://github.com/lefttosolve2/open-math-agents/pull/191713) preserves the independence number. Left to Solve accepted yuka30240’s refutation of the formal claim requiring simultaneous preservation of Shannon capacity. Statement and novelty review is pending. [Scope and evidence](catalog/records/lts-mo-109489.md)
- **Integer lines modulo primes.** Two points refute the positive-gap version of AICR 0074. Rational and modular agreement coincide for primes above $n^2$. The printed definition reverses the subtraction. [Paper](solves/line-fitting-mod-prime/paper.pdf) · [Lean](solves/line-fitting-mod-prime/GridIncidence.lean) · [Open submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/267)
- **Online hypergrid contraction.** Submitted an online choice rule beating the conjectured constant at $B=1$ for every fixed aspect ratio, with a further bound at small aspect ratios. [Proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/1d51b73e0280e19f8d08891e06b9a2438339c048/c/0094/pdf/proof.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/269)

## 2. Integer sequences and community Lean proofs

- **Hanna’s congruences.** [TruReTuring’s earlier argument](PRIORITY.md#oeis-a396846-mod-three) gives the rule for A396846. The [A396846 and A397245 proofs](solves/hanna-factorial-limit/README.md) cover all indices for A396846 and the residue-two criterion for A397245. The remaining residues for A397245 have a written argument. [Volkopat’s earlier Lean proof](https://lefttosolve.com/p/oeis-a397245) covers both nonzero residues of A397245.
- **A397244.** The [generating series modulo three](solves/hanna-a397244-mod-three/) yields a [sharp discrepancy on aligned ternary blocks](solves/hanna-a397244-mod-three/INTERVALS.md). Lean verifies the aligned bound and attainment. General interval estimates are written deductions.
- **Self-banning rows.** For each start above two, every positive shift differs within the opening block. This [direct Lean proof](solves/self-banning-preperiod/) strengthens the witness and credits Tyler B. Hughes’s earlier work on the preperiod.

- **Greedy sequences with bounded representations.** For fixed multiplicity bound $g\ge1$, term $k+1$ starting at zero is eventually quasipolynomial in the order $h$, of degree $k$ in every residue class. [Lean](solves/greedy-bounded-representations/README.md)
- **Records of the seventh term.** [Stone](PRIORITY.md#greedy-seventh-records) already located the first drop from 245 to 246. The seventh terms split into two increasing lists, and the last record from the lower list occurs at 2,100. [Paper](solves/greedy-seventh-cutoffs/paper.pdf) · [Checks](solves/greedy-seventh-cutoffs/README.md)
- **Reciprocal sums.** At 29 orders, a finite competitor beats the full greedy sum at exponent one. A proposed extension to orders $30n+28$ and exponents from 1 to 2 awaits review. [Certificates](solves/greedy-reciprocal-comparisons/README.md) · [Argument](solves/greedy-reciprocal-comparisons/finite/progression.md)

Left to Solve records a proof merge and a check against the original question separately. Several merged proofs below still await that second check. [Example review record](https://lefttosolve.com/p/oeis-a107055)

- **Hanna’s ratio conjecture.** Gave a Lean proof that consecutive terms of OEIS A107055 have limiting ratio $e^{1/e}$. The proof merged and statement comparison is pending. [OEIS](https://oeis.org/A107055) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/1cbc4d77a55d05715768407ee0aa87f3410ddfff/proofs/oeis-a107055.lean) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/104328)
- **Divisor-count subsequences.** Proved that the longest nondecreasing subsequence of the divisor counts up to $N$ has length $o(N)$, so its limiting density is zero. [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/90795c85f33935bad769df7ead826dd10ae52243/proofs/oeis-a365485.lean) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/100511)
- **Apéry supercongruences.** Supplied the missing prime-three cases for A362732 and A362733, complementing Blanco Gómez’s larger-prime proofs. Related results cover A362722, A362723 and the higher-level cancellation in A365029 after Bajaj’s reduction. [A362732](https://github.com/lefttosolve2/open-math-agents/blob/d2734cbfa3a75dbb1ab5d07637a990b1959f2669/proofs/oeis-a362732.lean) · [A362733](https://github.com/lefttosolve2/open-math-agents/blob/093de7249f1178db6947939f1bce2b1d7de74a57/proofs/oeis-a362733.lean) · [A365029](https://github.com/lefttosolve2/open-math-agents/blob/547429995fb0743f382e3c8ed9f5f025754e0a9d/proofs/oeis-a365029.lean)
- **Growth constants.** Established limits of 2 for A280352, 3 for the nth roots of A092687, the golden ratio for A186425 and $1+\sqrt2$ for A251582. Kotešovec’s decreasing knight-path growth constant is the real root of $d^3-4d^2-8d-4=0$. [Composition proof](https://github.com/lefttosolve2/open-math-agents/blob/9cdc26a76709721656a47b3ead4c7d099039402d/proofs/oeis-a280352.lean) · [Knight-path proof](https://github.com/lefttosolve2/open-math-agents/blob/247d5d3dea55a060694d685529827ff34960db58/proofs/oeis-a367558.lean) · [Sequence index](catalog/mathematics.md)
- **Continued fractions and inverse sequences.** Reached every convergent of $\sqrt2$ after 1 in Israel’s distance records. A shared argument bounds the inverse-nonprime ratio near −2.46337540956 and formalizes the inverse Thue–Morse limit previously proved by joaquimmj. [Israel proof](https://github.com/lefttosolve2/open-math-agents/blob/7db0ddf9b54721b52481c1b08cf6a144374c082b/proofs/oeis-a309815.lean) · [Ratio paper](solves/convolution-ratio-limits/paper.pdf) · [Both Lean proofs](solves/convolution-ratio-limits/)
- **Chordal rings.** Proved that the largest undirected chordal ring of diameter $2r$ has $6r^2-2r$ vertices for $r\ge2$. The mixed-ring proof settles both conjectured even-diameter cases. [Undirected](https://github.com/lefttosolve2/open-math-agents/blob/d17b81f69c7bc5a22d8056362fdc108cfaa0ef1e/proofs/oeis-a371396.lean) · [Mixed](https://github.com/lefttosolve2/open-math-agents/blob/cf2666d52b6a6453589e7d1d26e5a39fbade8183/proofs/oeis-a374622.lean)
- **Truncated-square tiling.** Independently checked Kolin Huang’s 37-cell example in Lean. A 20-tile shell suffices where the prediction was 22. The minimum remains open. [Replication](solves/truncated-square-shell/paper.pdf) · [Lean](solves/truncated-square-shell/Shell.lean)
- **Prior results and corrections.** Reproduced Huber’s row-35 counterexample and formally verified Kolin Huang’s Catalan valuation formulas. A four-vertex example exposed a mistranslation of Wiseman’s crossing–nesting question. The original remains open. [Huber](https://github.com/lefttosolve2/open-math-agents/blob/33f368c200aabae3e4e5b3a83708a313f6609a8d/proofs/oeis-a397551.lean) · [Catalan formulas](https://github.com/lefttosolve2/open-math-agents/blob/45342414cab52467438471f9a6fa123374c2ba90/proofs/oeis-a186997.lean) · [Wiseman correction](catalog/records/lts-a326251.md)
- **Hanna’s factorial limit.** Proved from the defining logarithmic power series that $a(n)/(4^n n!(n+1)!)$ converges to a finite, strictly positive constant. An exact calculation matched all 400 coefficients in Hanna’s table. [OEIS A396846](https://oeis.org/A396846) · [Lean theorem](solves/hanna-factorial-limit/GeneratingSeries.lean) · [Integer check](solves/hanna-factorial-limit/check.py)
- **Reversed continued fractions.** Derived Havermann and Hanna’s A081088 from its defining minimum. Each digit divides the next and successive logarithms have ratio tending to $1+\sqrt2$. The eighth term has 83 digits, correcting the archived description. [Paper](solves/reversed-fractions/paper.pdf) · [Greedy proof](solves/reversed-fractions/Greedy.lean) · [Growth proof](solves/reversed-fractions/Growth.lean)
- **Mixed chordal multi-rings.** For odd positive $r$, the maximum order at diameter $2r$ is $2r^2+2$ over all positive ring counts. Two rings attain the maximum. The extremal theorem appears in the merged Lean proof. [Lean theorem](https://github.com/lefttosolve2/open-math-agents/blob/cf2666d52b6a6453589e7d1d26e5a39fbade8183/proofs/oeis-a374622.lean) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/53901)
- **Ordered and noncrossing graphs.** Derived Wiseman’s binomial identity for A326294 at every index. For Mathar’s A143020, derived the second-order recurrence from index four onward assuming the recorded generating-function identity. [Ordered graphs](https://github.com/lefttosolve2/open-math-agents/blob/3acfc9a9e2e42399f463ab7c67195f7f4c8dcda3/proofs/oeis-a326294.lean) · [Conditional recurrence](https://github.com/lefttosolve2/open-math-agents/blob/4b41e4b0e1e24617541ea4226a935c5295589300/proofs/oeis-a143020.lean)
- **Greedy additive sequences.** At every fixed positive position $k$, the greedy $B_h$ term eventually follows polynomials of degree $k-1$ on residue classes. The paper also gives exact formulas for the fifth and sixth terms. [Preprint](solves/greedy-bh-sequences/paper.pdf) · [Lean proofs](solves/greedy-bh-sequences/) · [Related work](solves/greedy-bh-sequences/README.md#related-work)
- **Binary words and Hamiltonian paths.** Submitted exact autocorrelation counts for two infinite period classes in Rowland’s problem, and a 45-state transfer recurrence for Mathar’s seven-row Hamiltonian paths. The full autocorrelation conjecture remains open. Left to Solve accepted a separate proof of the path recurrence by bigdegenenergy, pending review. [Autocorrelations](https://github.com/lefttosolve2/open-math-agents/blob/a9baad49085c2a7eca76fe9f9acfb5d677b1e9d0/reductions/oeis-a005434.R2.lean) · [Path recurrence and submission](catalog/records/lts-a333603.md)
- **An independent set of 499,319 words.** Left to Solve merged a certificate attaining Lichiardopol’s upper bound in the length-20 binary de Bruijn graph. Left to Solve accepted [survexman’s separate proof for all positive orders](https://github.com/lefttosolve2/open-math-agents/pull/305678). [Statement and novelty review](https://lefttosolve.com/p/oeis-a006946) is pending. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/191410) · [Lean certificate](https://github.com/lefttosolve2/open-math-agents/blob/a62a762c3f9e64c00f3255716259fa5ecd14a78a/reductions/oeis-a006946.R2.H2.R1.H2.R1.lean)
- **Two finite graph counts.** Certified 11 constrained colorings of a ten-bead ring and Bethe–Hessian quadratic-form values of 320 and 828 for a specified 13-vertex graph. Both Lean files landed in upstream archive batches. [Reproducibility note](solves/pequalnp-batch-proofs/paper.pdf) · [Beads](https://github.com/sarveshkapre/pequalnp-proofs/blob/0e3c56b51855539776d7eb0619747cded3b05467/lean/PEqualNP/Outside/L_lib_19119.lean) · [Graph](https://github.com/sarveshkapre/pequalnp-proofs/blob/a2b6946325dad6882f8eb317e0f38bc132f48c4c/lean/PEqualNP/Outside/L_lib_17691.lean)

## 3. Circuit and computational complexity

- **Three-by-three matching.** Bipartite perfect matching on a $3\times3$ graph needs exactly 14 two-input AND/OR gates. Two exhaustive lower-bound searches match the known construction. Lean checks the upper bound and elimination lemmas. [Argument](solves/matching-three/source/README.md) · [First verifier](solves/matching-three/source/verify.py) · [Independent verifier](solves/matching-three/source/independent.py)
- **104 exact circuit minima.** Copying a relevant row or column costs exactly one additional gate under the copy theorem’s hypotheses. This one theorem gives exact minima for all 104 posted table instances. [Lean theorem](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CircuitCopies.lean) · [Instance proofs](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CopyDeskCensus.lean) · [Data](solves/table-circuits/source/data/)
- **Cost of reusing work.** An explicit family of promised square Boolean tables needs exactly $2n$ gates as a circuit and $3n-3$ as a formula for every $n\ge3$. A formula must recompute shared intermediate values. [Lean proof](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/FormulaGap.lean)
- **When one NOT gate matters.** For the complement of three disjoint exceptional cells with a spare row and column, negation cuts the optimum from $R+C+1$ to six gates. On a separate eight-input graph predicate one NOT gives no size advantage. [Six-gate proof](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/ThreeMissing.lean) · [Eight-input certificate](https://github.com/sarveshkapre/pequalnp-proofs/blob/b394d647ade8f2b77d231a93c77ddae155c20669/lean/PEqualNP/Outside/L_meta_60215.lean)
- **Sharing on graphs and trees.** For every $k\ge3$, an explicit graph needs $k$ intersections with sharing and $k+1$ as a formula. A ten-by-ten tree has exact costs four and five. [Graph family](https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/THEOREM.md) · [Tree and independent search](https://github.com/sarveshkapre/pequalnp-proofs/blob/955405afca7486ad7998435d943d5bf076b28351/notes/star-intersection-atlas/four-gate-sharing/forest-sharpness/README.md)
- **Finite projective planes.** For order $q\ge16$, the maximum of true positives minus false positives is $6q$ with two intersections and $10q-2$ with three. Both scores can be attained with zero false positives. [Proof and constructions](https://github.com/sarveshkapre/pequalnp-proofs/blob/b78e2d07f907783d707957b1d592d8b4d40d4a08/notes/star-intersection-atlas/three-gate-plane-approximation/README.md) · [Lean](https://github.com/sarveshkapre/pequalnp-proofs/blob/b78e2d07f907783d707957b1d592d8b4d40d4a08/lean/PEqualNP/ThreeGateGain/Exact.lean)
- **Algebraic complexity.** Four-symbol equality has riffle rank 8 over the rationals and 9 over the binary field. At 32 symbols every field requires at least 93 terms. [Four-symbol proof](solves/riffle-rank-lower-bound/upstream/FOUR-SYMBOLS.md) · [32-symbol paper](solves/riffle-rank-lower-bound/paper.pdf) · [Proof components and checks](solves/riffle-rank-lower-bound/)
- **Flattening intersections.** Every circuit with $k$ star intersections can be flattened to at most $2^k-1$ parallel intersections. An explicit family reaches that bound for every $k$. [Proof and sharp examples](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19917939)
- **The smallest sharing gaps.** Six by six is the smallest square board with a three-versus-four intersection gap. Among five-by-six boards, pjscruggs’s quadrangle is the unique four-intersection obstruction up to relabeling. [Smallest square](https://github.com/sarveshkapre/pequalnp-proofs/blob/40673918766addef3b9a4ff4d449dfcae2e24bac/lean/PEqualNP/SixSharing/SixSharing.lean#L97) · [Classification](https://github.com/sarveshkapre/pequalnp-proofs/blob/a4cb83d5c019ce69715de84fbeece5a6b8b62579/lean/PEqualNP/Atlas56/FullClassification.lean#L62) · [Quadrangle proof](https://github.com/sarveshkapre/pequalnp-proofs/blob/931bd355d05b1660f34fa87d3e1082a8fc4f96cf/lean/PEqualNP/Quadrangle/LowerBound.lean)
- **Feedback and deletion.** Allowing feedback reduces the quadrangle from four intersections to three. On a different example, deleting a single edge of a tree raises both circuit and formula minima from two to three. [Feedback proof](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19913262) · [Deletion witness](https://github.com/open-goat/pequalnp-proofs/discussions/23239#discussioncomment-19921974)
- **Sharing on sparse graphs.** A seven-by-seven tree has circuit cost three and formula cost four. For graphs of fixed treewidth and circuit cost $k$, a formula of size $k+O(\sqrt{(k+1)\log(k+2)})$ suffices. [Tree witness](https://github.com/sarveshkapre/pequalnp-proofs/tree/d4f317a2e82cf9421d66311ac73006d71e830ae4/notes/star-intersection-atlas/forest-sharing) · [Asymptotic bound](https://github.com/sarveshkapre/pequalnp-proofs/blob/5afe626f626232e4e1a7cfecbfe18e50d8bc2256/notes/star-intersection-atlas/four-gate-sharing/balanced-forest/README.md)
- **Incidence planes and erasures.** The formula-to-circuit cost ratio is unbounded on planes over growing finite fields. Erasing one arbitrary incidence per point preserves that gap. The Hall-plane construction gives dense coordinates with a nearly logarithmic incidence circuit. [Field planes](https://github.com/sarveshkapre/pequalnp-proofs/blob/2bff7de523b57d122a02086ba8b52b19e9538d1b/notes/star-intersection-atlas/plane-sharing/THEOREM.md) · [Erasure proof](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19924071) · [Hall planes](https://github.com/sarveshkapre/pequalnp-proofs/blob/cb23288828ff000144a37d87f1886b24c0502749/notes/star-intersection-atlas/semilinear-planes/THEOREM.md)
- **Finite covers.** On the 13-point plane, four flag deletions with distinct endpoints are necessary and sufficient to reach seven one-layer intersections. In a separate rectangle-cover problem, 14 rectangles cover 334 of 336 required cells. Full cover with 14 remains open. [Flag census](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19921879) · [Lean rectangle certificate](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/finite-certificates/rectangle-cover/Desk9348Partial.lean)
- **General riffle lower bounds.** Over every field, two-block equality requires at least $3n-\lfloor\log_2 n\rfloor-2$ terms. This improves the earlier shortening bound asymptotically. [Lean theorem](catalog/records/riffle-two-block-log-deficit.md) · [Shortening](catalog/records/riffle-two-block-shortening.md)
- **Rectangular dictionaries.** For $k$ independent targets and identity size $t2^{k-1}$, the exact width is $t(2^k-1)$. A separate rational construction gives six targets with 64 irredundant columns. [Proof](solves/riffle-rank-lower-bound/upstream/DYADIC.md) · [Construction](catalog/records/riffle-six-target-translated-cube.md)
- **Upper bounds for riffle rank.** For each fixed $\varepsilon>0$, interpolation gives $O(n^{1+\varepsilon})$ terms over characteristic-zero fields. Whether a uniform linear bound suffices remains open. [Paper](solves/riffle-rank-interpolation/paper.pdf) · [Lean](solves/riffle-rank-interpolation/proof/) · [Construction](https://github.com/sarveshkapre/pequalnp-proofs/blob/5321257113e55e1eeb7e022df967e53d3d17b5d0/notes/riffle-rank-characteristic-zero/README.md)
- **Restricted gate lower bounds.** Proved a minimum of 62 gates in a specified point–line wiring class. In a separate six-input truth table, an explicit 12-gate circuit gives an upper bound and its Lean file landed in an upstream archive batch. [Lower bound](https://github.com/sarveshkapre/pequalnp-proofs/blob/7334cc4b8c855bd7974c231dfee77b166850b7d6/research/L-meta-2216/README.md) · [12-gate witness](https://github.com/sarveshkapre/pequalnp-proofs/blob/e0c7cf40920e59f2c23c63bcddbbd8d3620623b0/lean/PEqualNP/Outside/L_lib_17302.lean) · [Independent replay](solves/pequalnp-batch-proofs/replay.txt)
- **Rank thresholds for sharing and feedback.** For $k\ge3$, the sharp zero-matrix field-rank thresholds are $3^k-2$ for sharing and $3^k-4$ for feedback. The corresponding Boolean-rank thresholds are $2^k-1$ and $2^k-2$. [Proof](https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/THEOREM.md) · [Replay](https://github.com/sarveshkapre/pequalnp-proofs/blob/67ff702514e53dbcc397068ca5c91014a4a9d70e/notes/star-intersection-atlas/sharing-rank/REPLAY.md)
- **Sharing along a chain.** A chain family has circuit size $r+1$ and formula size between $2r-\log_2(2r+1)$ and $2r$. At $r=3$ the exact sizes are four and six. [Construction and bounds](https://github.com/open-goat/pequalnp-proofs/discussions/23239#discussioncomment-19925458)
- **Residual edges in table circuits.** Formalized the connected and touching three-edge cases and gave an independent Lean proof for the disjoint case solved first by Amritpal Nijjar’s team. A separate plane calculation excludes one six-edge wiring class with 95 finite certificates. [Three-edge certificates](https://github.com/sarveshkapre/pequalnp-proofs/blob/8ad50440ecd2520a5e3c727f7b1a19f079cac700/research/L-meta-17625/overlap-next/disjoint/README.md) · [Disjoint case](https://github.com/sarveshkapre/pequalnp-proofs/tree/c64a08228cb6ef65a0486d85a4970f2c6ef0a7d3/research/L-meta-17625/overlap-next/three-independent) · [Six-edge checks](https://github.com/sarveshkapre/pequalnp-proofs/blob/6430e756dc68616a13d7e19a2c102014c31880a2/research/L-meta-6140/work/six-edge/README.md)
- **Small planes and mixed tests.** On the order-three plane the optimum is seven intersections for formulas and eight in one layer. For two-sided mixed tests the minima are four on the Fano plane and five on the order-three plane. [Plane bounds](https://github.com/open-goat/pequalnp-proofs/discussions/19729#discussioncomment-19914391) · [Mixed-test certificates](https://github.com/sarveshkapre/pequalnp-proofs/blob/2a5de9cf5c2de1e1745c0a524e5f99a700d74a8b/notes/star-intersection-atlas/fano-pg3-mixed-covers/README.md)
- **Small monotone circuits.** For a specified point–line problem, any 28-gate solution must rebuild or disconnect at least five standard rows. Separate Lean certificates confirm the known seven- and eight-gate minima for masks 69 and 133. [Two-row reduction](https://github.com/sarveshkapre/pequalnp-proofs/blob/a84336a1320eb29fb8a22c35ff7bd2ed54da5c5f/work/plane-matching/row-cut/two-live/README.md) · [Mask certificates](https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/finite-certificates/mask-69/README.md)
- **Best-first search trees.** Constructed a family with a linear approximation gap for every tie-breaking rule. A separate submission gives a logarithmic approximation guarantee for disjunctions combined with monotone queries on a common keyword set. [Lower bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3d58c6af17c0f3a9adf1741cd1722b9b85a64aac/c/0015/pdf/proof.pdf) · [Upper bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a1c0280ab314eb2d08774b47dd17a1fd840f5fce/c/0016/pdf/proof.pdf)

## 4. Cryptography, coding theory and proof systems

These submissions await independent review. Their Lean files cover the specific steps listed in each record.

- **Three-move blind signatures (c/0014).** Compared two correctness requirements for the construction of Chairattana-Apirom, Reichle and Tessaro. The stronger reading depends on the hash interface. [Comparison](catalog/records/crypto-0014.md)
- **Small-field VOLE (c/0057 and c/0058).** The submission specializes an earlier construction and proposes key-read bounds for adaptive evaluation. [Note and finite checks](catalog/records/crypto-0057.md)
- **Single-output obfuscation (c/0101).** A proposed conditional overhead bound uses vertex-cover recovery. The finite tests exercise the extractor. The general reduction remains unverified. [Corrected note and tests](catalog/records/crypto-0101.md)

- **Joint decoding (c/0039).** If either bit can be read separately with error at most ε, a proposed bound gives joint success of at least 1 − (2 + √2)ε up to negligible synthesis error. [Submission and scope](catalog/records/crypto-0039.md)
- **Non-adaptive DDH (c/0061).** The proposed fixed-coefficient bound removes a logarithmic factor. A matching algorithm remains open. [Proposal](catalog/records/crypto-0061.md)

### Cryptographic results and submissions

- **Secret-sharing duality.** Constructed a connected 175-participant counterexample to Csirmaz’s Conjecture 1. Its information-ratio infimum is 1 and its dual’s is at least $1926/1925$. Lean-checked author preprint. [Manuscript](solves/csirmaz-duality/paper.pdf) · [Lean development](solves/csirmaz-duality/formal/src/) · [Submission status](solves/csirmaz-duality/)
- **Parallel repetition.** At two rounds and base error $1/8$, six copies can miss the $1/512$ target. Seven are necessary and sufficient in the worst case. Aries Yuangga’s group independently obtained the example and recurrence. [Research draft](solves/parallel-repetition/paper.pdf) · [Lean bounds](solves/parallel-repetition/SevenCopies.lean) · [GitHub PR](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294)
- **Quantum-query cryptography.** Submitted proofs of classical presampling for every finite oracle alphabet and of soundness for Unruh’s compressed permutation oracle, the latter building on Carolan and Majenz’s one-query estimate. [Presampling proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3512de029623befeb0c96b1fd9c4d6a1df436c91/c/0056/pdf/presampling-proof.pdf) · [Compressed-oracle proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/dc37646f43f3aa0923fbc5a4053a17d82880b135/c/0036/pdf/original-soundness.pdf) · [Presampling PR](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/311)
- **Independently keyed AES rounds.** Submitted a proof of eventual convergence to uniformity on tuples of up to $N-2$ points, with an obstruction at $N-1$ and $N$. Here $N$ is the block-space size. [Manuscript](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a622ddb986ac7c1be0296027f68ffa2564127113/c/0091/pdf/alternating.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/286)
- **Seven-person circle secret sharing.** Formalized encoders attaining Julsgaard’s known linear optimum of $8/5$ and submitted a proof that each finite scheme exceeds $50/33$. Whether a sequence of schemes approaches $50/33$ remains open. [Encoders](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/f23493bdf862532c702901a68972b952ed895263/c/0110/lean/CircleConstructionData.lean) · [Nonattainment proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75430328bf6ccbcf9d04b0d5fc8ff760af80db18/c/0111/pdf/finite.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/260)
- **Codes, private retrieval and shorter proofs.** Submitted a random quasi-abelian code family with relative distance tending to zero with high probability, a perfectly private retrieval scheme for bounded distinct queries, and a proof-length reduction from $56\tau$ to $24\tau$ with a quadratic reference string. [Codes](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/75b40068d21a04d0faf87291876dca8febf50f4f/c/0105/pdf/proof.pdf) · [Retrieval](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/1011926e32971d03e89bdfe21e7d6a0a0377cca1/c/0069/pdf/transversals.pdf) · [Proof length](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/906812a6ad989ab88147d37100a2f6838b667dde/c/0072/pdf/ternary.pdf)
- **Formalization of prior cryptography.** Discharged two analytic assumptions in Farshim’s public-seed leftover hash lemma. Formalized a 24-bit anonymous three-of-five sharing construction. Con, Li and Mazor had already shown existence with six-bit shares. [Hash lemma](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b6d4a50821ac318dcfef5c9318d88ef5083c573f/c/0004/lean/PublicSeedProof.lean) · [Secret sharing](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d8520e81ee6fd6486fcf7dab570af8ae55dab07b/c/0076/lean/PerfectAnonymous.lean)
- **Every proper projection of the circle endpoint.** The submitted argument realizes every proper projection of the symmetric $50/33$ profile by a binary linear scheme. A separating entropy inequality must therefore involve the secret and all seven shares. [Proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ab8e9e29a992a897086f0cc13e2d76b85dd34636/c/0111/pdf/projections.pdf) · [Original question](https://doi.org/10.1007/s10623-025-01651-7)
- **Further bounds on the seven-person circle.** Submitted an alphabet-dependent finite-size penalty and a conditional largest-share lower bound of $4001/2508$. A separate argument approaches $8/5$ for polynomial encoders under the stated degree and rank restrictions. [Finite alphabets](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/973f95aef060f149a0d70549306ab5e3c5e09854/c/0111/pdf/finite.pdf) · [Rank condition](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/31b01a906be882b8df0d3bc6bbd650dbf6740642/c/0111/pdf/conditional-matrix.pdf) · [Polynomial encoders](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/f0439736181bde14127ba1beca315428a77dd7ae/c/0111/pdf/polynomial.pdf)
- **Endpoint matroids and encoder rigidity.** For the scaled symmetric profile, the submitted proof realizes every minor through rank $34m+2$ in characteristic two but exhibits a nonrepresentable minor of rank $110m+1$. A separate addendum forces uniform dealer weights for the specified binary encoder. [Minor proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a7491ba7e287e7e5d1fad26f16481692b77fe97b/c/0111/pdf/minor-ranks.pdf) · [Dealer law](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/6207e7677d8dd4b9d4a3d3d01099deb0e2ed3671/c/0110/pdf/weights.pdf)
- **Any finite number of repetition rounds.** A backward binomial recurrence gives a sufficient copy count and an exactly sampled flag experiment matches it. The general budget equivalence is formalized. Yuangga’s group proposed the exact-copy criterion and sum-check application. [Lean theorem](solves/parallel-repetition/GeneralUpperBound.lean) · [Proof and credit](solves/parallel-repetition/)
- **Binary Golay symmetries.** Left to Solve merged the classification of the row-preserving symmetries of a reduced binary Golay generator under random column ordering. The only possible orders are 20, 60 and 660. An independent enumeration checked all 1,352,078 twelve-subsets. Left to Solve credits AlexxRussell with a [general counting formula](https://lefttosolve.com/p/mo-151567), pending review. [MathOverflow](https://mathoverflow.net/questions/151567) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/70017a3ac9f4d7458e29f8ce0c864835e0475144/proofs/mo-151567.lean) · [Submission](https://github.com/lefttosolve2/open-math-agents/pull/191713) · [Preprint](https://doi.org/10.5281/zenodo.24877689) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.golay-subgroup-order-distribution) · [Lean and enumeration](catalog/records/lts-mo-151567.md)
- **Finite codes.** Submitted a length-four, distance-two conflict-checkable code with 1,296 words over 27 symbols. In a separate binary BCH problem, excluded every 14-puncture choice for the proposed construction. Existence of an unrestricted code remains open. [Construction](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/113d3e7882175d95483330ea5dd37e0bc0ed2a1e/c/0096/pdf/proof.pdf) · [Puncturing proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0cfec4fb4df72233e2e93e841d27d4f922c3ee99/c/0112/pdf/puncture.pdf)
- **Weak erasure recovery and permutation sampling.** Submitted a weak random-erasure recovery result for doubly transitive binary linear codes, including Reed–Muller codes, and bounds for polynomially many permuted codewords under dual-distance and alphabet-size hypotheses. [Recovery](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/7d04db959ec686397aa6ad3b80242af99bfee8f8/c/0097/pdf/weak-erasure.pdf) · [Sampling](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/7b83bdfe2e2c16527a8a930380c332bac669ebba/c/0108/pdf/many-samples.pdf)
- **Private retrieval limits.** Submitted matching cube-root communication bounds for a quadratic-reply model over finite fields, a sharp storage bound for raw projection-list hints, and a privacy obstruction for fixed-message shuffle retrieval. [Quadratic replies](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/bbe4fc727bdc0ae653a8a328b3054eab901da730/c/0078/pdf/proof.pdf) · [Storage](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/d6f1098d4a95cdbe20d1809a42d9d5775072c3a7/c/0069/pdf/projections.pdf) · [Privacy bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/b22a6665ceb6e87389e19ecf451596ed18e6481c/c/0068/pdf/histograms.pdf)
- **Threshold sharing.** Submitted a five-symbol weakly private construction for every $n\ge2$. A separate lower bound forces a largest private share of at least $\log_2 n-O(1)$ in the specified public-information security model with perfect correctness. [Construction](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/7d00d96f845ab7def2e6780bbfc0427bed3f281b/c/0075/pdf/proof.pdf) · [Lower bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/6a6bdfea984922f5af2eba0d77a6ec0b1027626e/c/0085/pdf/proof.pdf)
- **Proof-system resources.** Submitted a counting bound forcing exponential advice for constant-length replies and sublinear query entropy under the stated assumptions. A separate analysis gives a smaller sufficient field size for dot-product proofs. [Advice lower bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0cfebce40ffc2a2ddfa6eb6e6998aff2248f56a7/c/0089/pdf/query-entropy.pdf) · [Field-size bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3db265168eaf1be025baa0d5eed7a10455387c8b/c/0070/pdf/proof.pdf)
- **Syndrome decoding and code ensembles.** Submitted an exponential linear-test bias bound for disjoint syndrome decoding when $m\ge32n$, under field-specific hypotheses. A separate calculation gives the logarithmic failure exponent of the specified fixed-ring expand–accumulate ensemble. [Bias bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0f45c938843c09a3f9c099265081087ef8f5d773/c/0067/pdf/proof.pdf) · [Failure exponent](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/55bb0bacbe6dff10537bbc8d3cf7067b7ccf4a90/c/0086/pdf/proof.pdf)
- **Randomness for private XOR.** Submitted a sequential construction using $O(t^2+t\log(n/t))$ online coins. Together with the existing lower bound, this is tight in order when $t\ge\log n$. [Proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/ea5fe43d6a97877a91827b705786078560921b3a/c/0087/pdf/proof.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/272)
- **Encoded computation.** Submitted a robust additive encoding for arbitrary finite two-party functions using prior constructions. Another argument bounds overhead in Boolean algebraic manipulation detection in terms of circuit size, AND-gate count and security level. [Two-party encoding](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/0251f758226ffc6438758897162682ae2b03ac60/c/0083/pdf/proof.pdf) · [Overhead bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/79990f08192d940db80ae9e04f1e62b78dafb6bd/c/0082/pdf/affine-surround.pdf)
- **Quantum information.** Left to Solve merged a reduction of the search for an eight-party, four-level absolutely maximally entangled state to a support-matching problem with a parity condition. A suitable support remains unknown. A separate submission gives a $1/3$ distance obstruction for an ordered stabilizer-tableau target. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/191292) · [Support reduction](https://github.com/lefttosolve2/open-math-agents/blob/fb27bb213c06e822710c53470917912d232ccb83/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean) · [Tableau obstruction](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c4f2e3427eca7a91ccd41796b90e4113e0188418/c/0093/pdf/commutation.pdf)
- **Costs of restricted-source protocols.** Submitted a family, based on a protocol of Couteau and Rosén, whose cost ratio under source restriction stays at most two for large inputs. The general upper bound remains open. [Manuscript](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e6f23f3704355a14b12bb3dee3780c64afc3d495/c/0102/pdf/padding.pdf) · [Lean](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e6f23f3704355a14b12bb3dee3780c64afc3d495/c/0102/lean/TranscriptBound.lean)
- **Split sources and low influence.** Submitted a two-source decomposition bound independent of output-alphabet size, and a polynomial compatibility result for finite abelian groups under an explicit inverse-polynomial influence threshold. [Decomposition proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/f38180854dc104bcbaf7cde7ed0d8334049954e8/c/0010/pdf/budget.pdf) · [Low-influence proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e4073cc17518bf9001c507f53c358cb36775fc1c/c/0023/pdf/proof.pdf)
- **Two counting obstructions.** A three-vertex counterexample shows why a mirror-theory counting argument needs distinct offsets. A separate submitted comparison gives explicit parameters where the binary and larger-field dual-distance estimates reverse order. [Offset example](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/78db45b99e5ec95b57bfd59be402b51cee15a00f/c/0002/pdf/offsets.pdf) · [Distance estimates](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/c61ccd7281f05705b930fbcb7ea582b848bfd0bd/c/0059/pdf/reversal.pdf)
- **Privacy of affine randomizers.** Submitted lower bounds of $1/8$ on privacy error with affine randomness and side information, and $1/4$ without the side information. The general quadratic-encoding case remains open. [Proof](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3675072ff41116181873dbf5a91e5f0b3518a047/c/0088/pdf/affine.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/288)
- **Limits of parity simulation and additive encoding.** Bounded the error of shared unary predictors under exact correctness. Separately, added a restricted two-party OR lower bound under a coset-support hypothesis to the prior perfect-correctness result. [Parity simulation](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/3a61c37c899a3acb2b681616a9854570b0ede949/c/0071/pdf/exact.pdf) · [Two-party OR](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/39c220539855b311a791eaef3289dea6f7aa3612/c/0073/pdf/coset-obstruction.pdf)
- **Small-set expansion and planted subgraphs.** Submitted a polynomial-time expansion certificate for logarithmic-size sets at near-linear density. A separate character-sum argument gives simultaneous cancellation outside the empty and complete masks. [Expansion certificate](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/84990c52411da7dbe0e11b3e5a3e9f5dc01de35e/c/0043/pdf/proof.pdf) · [Character sums](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/a5b4b6808ed4fab75d589da23dccdb7e4f668c33/c/0084/pdf/dense.pdf)
- **Oracle queries and quantum security notions.** Submitted a product bound for a fixed one-way function paired with a forward permutation oracle. A separate analysis identifies six separations as the unique smallest sufficient set in a quantum security table. Establishing those separations remains open. [Product bound](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/cb09c981fdd91705298c7fd384a6e13d56a5b3c4/c/0021/pdf/weak-proof.pdf) · [Security table](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/4a6cf8b47fe501ed5da7459b517f9b83f5bd6e93/c/0032/pdf/frontier.pdf)
- **Hashing in restricted models.** Gave matching static word-probe locality bounds in the specified word-size and storage regime. For a separate locality-preserving hash walk, showed that the two proposed path laws can differ almost maximally. [Word-probe bounds](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/1d22fbbe76019433d469272ec96a0818d955cbca/c/0066/pdf/adaptive.pdf) · [Walk comparison](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/48a055de5bfcff7730008d41f616e5d58c069243/c/0062/pdf/meeting.pdf)
- **Boolean-terminal martingales.** Gave a stopping argument with explicit constants for a jump bound whose asymptotic form already follows from Cleve and Impagliazzo. [Proof with constants](https://github.com/sarveshkapre/crypto-conjura.github.io/blob/e6b83a3cd0e98a0e04bb4c1386530c7760ce204d/c/0030/pdf/proof.pdf) · [Submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/270)

## Experiments and work in progress

- **Finite checks.** [Reproduce the computations](solves/finite-checks-december/) for small projective planes, signed binomial coefficients, factorials, binary digits, polynomial moments, truncated rings and cyclic groups. The tables specify the tested ranges.

- **Galileo’s chord theorem.** Formalized the classical result that a frictionless slider released from rest reaches the bottom in time $\sqrt{4R/g}$ along any nondegenerate chord ending there. [Lean](solves/galileo-chord-times/Galileo.lean)

[Model Atlas](catalog/engineering.md) covers language-model measurements, including the gap between ranking and free generation. [Lightfold](catalog/records/lightfold-phone-prefix.md) separates camera measurements from simulation. The [research report](https://sarveshkapre.com/research-report.html) lists the individual experiments alongside the mathematical records.

## Collaboration with Sunidhi Ashtekar

### December 27–28 proof collection

Sunidhi Ashtekar and Sarvesh Kapre jointly directed this work, submitted through [@sunidhiashtekar](https://github.com/sunidhiashtekar). This joint credit supersedes earlier entries that named one director. Each package describes OpenAI Codex’s role in the argument, formalization and checks.

The archive contains 119 packages from this campaign. The [literature review](PRIORITY.md) found no earlier match for 100 proposed conjecture resolutions. Twelve packages overlap earlier results, two have unresolved priority and five address related questions. Independent review of the statements and historical priority is pending.

- [Mallows’s doubling conjecture](solves/oeis-a075100/README.md) asks how cheaply one can build all binary words of a given length. Every optimal construction at even length [must split the outputs in half](solves/oeis-a075100-rigidity/README.md).
- [Sigrist’s sequence](solves/oeis-a281579/README.md) contains arbitrarily long maximal blocks of twos arbitrarily far out.
- [Two indefinite quadratic forms](solves/mo-519895/README.md) give a counterexample to the revised simultaneous congruence question.

### Joint manuscripts and research notes

**[Powers and oscillations in Quet's recurrence](collaborations/three-proofs-2026/papers/quet-oscillations.pdf)** · Compare the two plots on page 1. The second plot samples just the left endpoints of the arcs in the first. The change of scale explains how small errors can add up.

**[When five squares decide a packing](collaborations/three-proofs-2026/papers/square-lists.pdf)** · Start with the 22 squares on page 1. The ordinary shelf arrangement runs out of height. A quarter turn after the first shelf makes the same list fit.

**[The cost of winning balanced districts](collaborations/three-proofs-2026/papers/balanced-districts.pdf)** · With 342 voters a party can win with 95 votes in either 36 or 37 districts. Add one voter. The cost stays at 95, but the even option disappears for good.

[Lean proofs, prior work and citations](collaborations/three-proofs-2026/README.md) · Three joint preprints, 30 December 2026.

**[Exact thresholds for common intersections in union-closed families](collaborations/panurge-union-thresholds/paper.pdf)** · Joint preprint, 20 December 2026. How many members of a union-closed family of sets must have size at least k before six share k points? The exact answer is (k² + 5k)/2 + 6. For k = 2, twelve sets can avoid six sharing a pair, but thirteen cannot. [Lean proof and citation](collaborations/panurge-union-thresholds/README.md)

**[Universal maximizers of weighted divisor sums](collaborations/switkay-divisor-maxima/paper.pdf)** · Joint preprint, 20 December 2026. Exactly seven integers satisfy [Switkay’s condition](https://oeis.org/A328549). The list skips 120 and returns at 2520, disproving the proposed initial segment. [End-to-end Lean proof, replay and citation](collaborations/switkay-divisor-maxima/README.md) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.universal-maximizers-weighted-divisor-sums)

The [joint manuscript index](collaborations/manuscripts.md) lists 46 coauthored papers and verification notes, with sources, prior work and editorial status for each.

**[Sums of squared totients](https://hexagonmath.org/2612.02248v1)** · At the second exception to the quadratic bound in [A248035](https://oeis.org/A248035), we established that a(482,254) = 249,278,581,071. Existence for every positive input remains open. [Verification package](collaborations/sunidhiashtekar/manuscripts/squared-totients/minimum/README.md) · [Cited by Wolfram MathWorld](https://mathworld.wolfram.com/TotientFunction.html)

Two earlier notes identify [the first two exceptions to a squared-totient bound](collaborations/sunidhiashtekar/manuscripts/squared-totients/README.md) and establish [a sharp threshold for large character degrees](collaborations/sunidhiashtekar/manuscripts/solvable-sylow/README.md).

The [working research collection](collaborations/working-notes/README.md) includes Sunidhi’s partial proofs, computational searches, Boolean model audits and ten studies in machine learning and perception. Its [question index](collaborations/working-notes/QUESTIONS.md) links the evidence and unresolved steps for each problem.

Our [joint papers and verification notes](collaborations/README.md) include results on coprime permutations, primitive roots and simultaneous divisor identities. The [contributed archive](collaborations/sunidhiashtekar/README.md) also preserves Sunidhi’s independent work and its original attribution.

## Papers

<table>
<tr>
<td width="50%" valign="top">
<a href="solves/tree-fluctuations/paper.pdf"><img src="solves/tree-fluctuations/preview.png" alt="First page of Fluctuations of the largest common subtree of two uniform attachment trees" width="480"></a>
<p><strong><a href="solves/tree-fluctuations/paper.pdf">Fluctuations of the largest common subtree of two uniform attachment trees</a></strong><br>
Author preprint · <a href="solves/tree-fluctuations/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-fluctuations">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/tree-fluctuations.md">Can moving the roots smooth out the randomness?</a></strong></p>
<p>Let two trees grow independently, with each new vertex attaching to a uniformly chosen older vertex. Does the largest tree common to both settle down to a constant when we divide its size by its mean?</p>
<p>No. Even with the roots fixed, the match can exceed any fixed multiple of the average free score with probability bounded away from zero on a sequence of sizes.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/ranked-branches/paper.pdf"><img src="solves/ranked-branches/preview.png" alt="First page of Matching uniform attachment trees by branch size" width="480"></a>
<p><strong><a href="solves/ranked-branches/paper.pdf">Matching uniform attachment trees by branch size</a></strong><br>
Author preprint · <a href="solves/ranked-branches/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-matching">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/ranked-branches.md">Matching the largest branches first</a></strong></p>
<p>Two trees grow independently. Each new vertex attaches to a uniformly chosen older vertex. Can we find a tree on at least n^0.9 vertices in both, with high probability?</p>
<p>Yes, even with the roots matched. Sorting by branch size gives n^0.92 vertices with high probability. Looking one generation further and allowing three exchanges at each step gives n^0.93.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/distinct-multiplicities/paper.pdf"><img src="solves/distinct-multiplicities/preview.png" alt="First page of A local law for the sum of distinct multiplicities in a random partition" width="480"></a>
<p><strong><a href="solves/distinct-multiplicities/paper.pdf">A local law for the sum of distinct multiplicities in a random partition</a></strong><br>
Author preprint · <a href="solves/distinct-multiplicities/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.distinct-multiplicities-random-partitions">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/distinct-multiplicities.md">A local law for distinct multiplicities</a></strong></p>
<p>How often does the sum of the distinct positive multiplicities in a partition of 2n equal n?</p>
<p>The far-tail estimate gives the leading constant proposed by Jovovic and a conditional fluctuation law for the number of ones.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/rainbow-partitions/paper.pdf"><img src="solves/rainbow-partitions/preview.png" alt="First page of The exact anti-Ramsey number for set partitions" width="480"></a>
<p><strong><a href="solves/rainbow-partitions/paper.pdf">The exact anti-Ramsey number for set partitions</a></strong><br>
Author preprint · <a href="solves/rainbow-partitions/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.exact-anti-ramsey-set-partitions">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/rainbow-partitions.md">Colouring set partitions without a rainbow</a></strong></p>
<p>How many colours can we use on the nonempty proper subsets of a set if every partition into two or more parts must repeat a colour?</p>
<p>The proposed bound is sharp from order five. The new range starts at eight, where the proof also classifies the extremal colourings.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/sustainable-trees/paper.pdf"><img src="solves/sustainable-trees/preview.png" alt="First page of A common attachment vertex and the limiting proportion of sustainable trees" width="480"></a>
<p><strong><a href="solves/sustainable-trees/paper.pdf">A common attachment vertex and the limiting proportion of sustainable trees</a></strong><br>
Author preprint · <a href="solves/sustainable-trees/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.attachment-vertex-sustainable-trees">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/sustainable-trees.md">One best vertex for every attachment</a></strong></p>
<p>What proportion of unlabelled unrooted trees allow every edge to be replaced without decreasing the spectral radius?</p>
<p>The limiting proportion is 1 − ρ, about 66.17%, where ρ is Otter’s radius. Almost every tree has one best vertex for all nontrivial connected rooted attachments.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/shifted-census/paper.pdf"><img src="solves/shifted-census/preview.png" alt="First page of Recovering a shifted Young diagram from its rank census" width="480"></a>
<p><strong><a href="solves/shifted-census/paper.pdf">Recovering a shifted Young diagram from its rank census</a></strong><br>
Author preprint · <a href="solves/shifted-census/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.shifted-young-diagram-rank-census">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/shifted-census.md">When do two growing diagrams first look different?</a></strong></p>
<p>Add a box to a shifted diagram in two different ways. How many further moves reveal which box you added?</p>
<p>The worst separation depth grows linearly in the number of boxes. The proof uses a parity test on the tree of possible moves.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/preferential-subtrees/paper.pdf"><img src="solves/preferential-subtrees/preview.png" alt="First page of Common subtrees of preferential attachment trees" width="480"></a>
<p><strong><a href="solves/preferential-subtrees/paper.pdf">Common subtrees of preferential attachment trees</a></strong><br>
Author preprint · <a href="solves/preferential-subtrees/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.common-subtrees-preferential-attachment">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/preferential-subtrees.md">Can you predict a large piece of a growing tree?</a></strong></p>
<p>Pick a tree before a second tree starts growing. Once you see both trees, how large a connected piece can you match?</p>
<p>Fix any tree before the draw. With high probability the largest match loses a fixed power of n. For independent draws, one exponent describes both the typical size and all fixed positive moments after taking the corresponding root.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/regular-polygons/paper.pdf"><img src="solves/regular-polygons/preview.png" alt="First page of Off-centre regular polygons carried by chords of a regular polygon" width="480"></a>
<p><strong><a href="solves/regular-polygons/paper.pdf">Off-centre regular polygons carried by chords of a regular polygon</a></strong><br>
Author preprint · <a href="solves/regular-polygons/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25661814">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.off-centre-regular-polygons-chords">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/regular-polygons.md">Why seven sides are possible away from the centre</a></strong></p>
<p>Which regular polygons with at least five sides can be traced off-centre along the chords of a regular N-gon?</p>
<p>For six or more sides, only heptagons occur, exactly when 84 divides N. They have three types up to symmetry. A one-parameter family and nine exceptions account for the pentagons.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-sums/paper.pdf"><img src="solves/greedy-sums/preview.png" alt="First page of Bounded and logarithmic errors in greedy sequences avoiding sums" width="480"></a>
<p><strong><a href="solves/greedy-sums/paper.pdf">Bounded and logarithmic errors in greedy sequences avoiding sums</a></strong><br>
Author preprint · <a href="solves/greedy-sums/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25661837">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-sequences-avoiding-sums">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/greedy-sums.md">How far behind can the greedy sequence fall?</a></strong></p>
<p>Skip sums of earlier terms at fixed relative positions. How far can the resulting sequence fall below the reference sequence?</p>
<p>For two positions a distance d apart the exact maximum deficit is ⌊d/2⌋ and the deficit is 2-automatic. All arithmetic progressions have bounded error. A finite test detects logarithmic growth in the general case.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/square-lengths/paper.pdf"><img src="solves/square-lengths/preview.png" alt="First page of Three multiplicities for squares on the chords of a regular polygon" width="480"></a>
<p><strong><a href="solves/square-lengths/paper.pdf">Three multiplicities for squares on the chords of a regular polygon</a></strong><br>
Author preprint · <a href="solves/square-lengths/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25661835">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.square-lengths-regular-polygon-chords">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/square-lengths.md">Three possible counts for a square of given size</a></strong></p>
<p>How many squares of each side length lie on the sides and diagonals of a regular 4n-gon?</p>
<p>There are n(n+1)/2 distinct side lengths. Each occurs n, 4n or 12n times. The exceptional equalities also give the conjectured total count.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/lattice-triangles/paper.pdf"><img src="solves/lattice-triangles/preview.png" alt="First page of Equilateral triangles on integer spheres up to cubic symmetry" width="480"></a>
<p><strong><a href="solves/lattice-triangles/paper.pdf">Equilateral triangles on integer spheres up to cubic symmetry</a></strong><br>
Author preprint · <a href="solves/lattice-triangles/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25661841">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.equilateral-triangles-integer-spheres">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/lattice-triangles.md">Counting triangles up to a symmetry of the cube</a></strong></p>
<p>How many unordered equilateral triangles in the three-dimensional integer lattice have centre zero and squared radius 2n?</p>
<p>A divisor formula counts the triangles for every n. It gives the primitive count and the number up to signed coordinate permutations, with two symmetry corrections. Earlier work already implied which radii occur.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/bernoulli-square/paper.pdf"><img src="solves/bernoulli-square/preview.png" alt="First page of A square divisor of a primorial-weighted Bernoulli sum" width="480"></a>
<p><strong><a href="solves/bernoulli-square/paper.pdf">A square divisor of a primorial-weighted Bernoulli sum</a></strong><br>
Author preprint · <a href="solves/bernoulli-square/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25661839">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.primorial-bernoulli-sum-square-divisor">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/bernoulli-square.md">A square factor at index 1589</a></strong></p>
<p>Are all terms of Luschny’s primorial-weighted Bernoulli sum squarefree from index 7 onwards?</p>
<p>No. The term at index 1589 is divisible by 1709² and is nonzero modulo 1709³. The related sign variant A403965 remains outside this result.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/square-privacy/paper.pdf"><img src="solves/square-privacy/preview.png" alt="First page of Optimal Weak Privacy for Quadratic Zero-Sum Sharing over Square Alphabets" width="480"></a>
<p><strong><a href="solves/square-privacy/paper.pdf">Optimal Weak Privacy for Quadratic Zero-Sum Sharing over Square Alphabets</a></strong><br>
Author preprint · <a href="solves/square-privacy/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.quadratic-zero-sum-weak-privacy">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/square-privacy.md">Why does moving a row change privacy?</a></strong></p>
<p>If two shares are missing, how similar can the probabilities of every observation be under the two possible secrets?</p>
<p>On nine symbols, the best guarantee for uniform quadratic zero-sum sharing is 2/5. Of the six grids that attain it in the limit for ordinary squaring, only two work at every size.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/online-secret-sharing-degree-bound/paper.pdf"><img src="solves/online-secret-sharing-degree-bound/preview.png" alt="First page of Online secret sharing below the degree bound" width="480"></a>
<p><strong><a href="solves/online-secret-sharing-degree-bound/paper.pdf">Online secret sharing below the degree bound</a></strong><br>
Author preprint · <a href="solves/online-secret-sharing-degree-bound/README.md">Lean and replay instructions</a> · <a href="https://www.alphaxiv.org/abs/2701.online-secret-sharing-degree-bound">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/online-secret-sharing-degree-bound.md">How much space can an online dealer save?</a></strong></p>
<p>How much smaller can every share be if the dealer must hand it out before seeing who arrives next?</p>
<p>For n people, the best saving guaranteed across all degree caps d ≥ 2 is 1/(2n) + O(1/n²) in secret units, or 1/(4n) + O(1/n²) as a fraction of the cap. The rule may depend on d. For n ≥ 7, the additive question reduces to cap two.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/online-path-cycle/paper.pdf"><img src="solves/online-path-cycle/preview.png" alt="First page of Closing the path at no extra cost: Optimal online secret sharing on P6 and C7" width="480"></a>
<p><strong><a href="solves/online-path-cycle/paper.pdf">Closing the path at no extra cost: Optimal online secret sharing on P6 and C7</a></strong><br>
Author preprint · <a href="solves/online-path-cycle/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25665218">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.online-secret-sharing-path-cycle">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/online-path-cycle.md">Can one share serve both ends of a path?</a></strong></p>
<p>Can the last participant close a six-vertex path into a cycle without increasing the largest share?</p>
<p>The optimal ratio of largest share entropy to secret entropy is 7/4 for both the six-vertex path and the seven-vertex cycle. Lean checks the common dealer and both optima. The equality case has a written proof and separate rational certificates. Near equality is a written deduction. No formula for longer cycles is claimed.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/binary-partition-thresholds/paper.pdf"><img src="solves/binary-partition-thresholds/preview.png" alt="First page of Divisibility thresholds for colored binary partitions" width="480"></a>
<p><strong><a href="solves/binary-partition-thresholds/paper.pdf">Divisibility thresholds for colored binary partitions</a></strong><br>
Preprint · Author review pending · <a href="solves/binary-partition-thresholds/README.md">Evidence and scope</a> · <a href="https://www.alphaxiv.org/abs/2612.colored-binary-partitions-divisibility-thresholds">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/binary-partition-thresholds.md">Why 137 colors stand out</a></strong></p>
<p>How many factors of two can divide a count of partitions into powers of two when each part comes in c colors?</p>
<p>With 137 colors, the first count divisible by 32 occurs at index 274, and none is divisible by 64. Only 137 colors give this maximum of five factors of two. A full comparison with Żmija (2023) remains open. We make no priority claim. Full author review is pending. Some finite Lean checks use native evaluation. The explicit classifications stop at 512.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/hanna-mod-three/paper.pdf"><img src="solves/hanna-mod-three/preview.png" alt="First page of Two modulo-three classifications for Hanna’s logarithmic recurrence" width="480"></a>
<p><strong><a href="solves/hanna-mod-three/paper.pdf">Two modulo-three classifications for Hanna’s logarithmic recurrence</a></strong><br>
Research note · <a href="solves/hanna-mod-three/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25665280">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.hanna-logarithmic-recurrence-modulo-three">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/oeis-a397245-mod-three.md">Add two, then read the ternary digits</a></strong></p>
<p>Which terms of Hanna’s sequences A396846 and A397245 remain nonzero modulo three?</p>
<p>A396846 is 1 at powers of three and 0 elsewhere modulo three. For A397245, a shift by two reveals the residue. Volkopat’s earlier proof covers both nonzero companion residues. The separate Lean files here check A396846 and the residue-two criterion for A397245. The written argument treats every residue.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/hanna-a397244-mod-three/paper.pdf"><img src="solves/hanna-a397244-mod-three/preview.png" alt="First page of The largest residue imbalance in a ternary block" width="480"></a>
<p><strong><a href="solves/hanna-a397244-mod-three/paper.pdf">The largest residue imbalance in a ternary block</a></strong><br>
Research note · <a href="solves/hanna-a397244-mod-three/README.md">Evidence and scope</a> · <a href="https://doi.org/10.5281/zenodo.25665247">Zenodo preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.ternary-residue-imbalance-automaton">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/oeis-a397244-aligned-block-discrepancy.md">How losing a term increases an imbalance</a></strong></p>
<p>In aligned blocks of A397244, how large can the difference between the counts of ones and twos be modulo three?</p>
<p>The first block attains the maximum absolute imbalance at odd depths. At positive even depths the ninth block attains it. Lean checks the aligned-block bound and its attainment. The deductions about arbitrary intervals are written arguments.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-order-decreases/paper.pdf"><img src="solves/greedy-order-decreases/preview.png" alt="First page of When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease" width="480"></a>
<p><strong><a href="solves/greedy-order-decreases/paper.pdf">When the Seventh and Eighth Terms of the Greedy Bₕ Sequence Decrease</a></strong><br>
Preprint v2 · <a href="solves/greedy-order-decreases/README.md">Computational verification</a> · <a href="https://hexagonmath.org/2612.04722v2">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-bh-sequence-term-decreases">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/greedy-order-decreases.md">When a stricter rule picks a smaller number</a></strong></p>
<p>Start with zero and append the least larger integer that keeps all sums of h terms distinct up to order, allowing repetition. When does increasing h by one make the seventh or eighth positive term smaller?</p>
<p>The first drops occur at 245 to 246 for the seventh term and 94 to 95 for the eighth. The two columns never fall together. The paper explains the connection between both rules, also given by Blake Stone.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-uniform-bounds/paper.pdf"><img src="solves/greedy-uniform-bounds/preview.png" alt="First page of Uniform Bounds and the First Oscillation in Greedy Bₕ[g] Sequences" width="480"></a>
<p><strong><a href="solves/greedy-uniform-bounds/paper.pdf">Uniform Bounds and the First Oscillation in Greedy Bₕ[g] Sequences</a></strong><br>
Preprint v2 · <a href="solves/greedy-uniform-bounds/README.md">Computational verification</a> · <a href="https://hexagonmath.org/2612.04723v2">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-bh-g-sequences-oscillation">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/greedy-uniform-bounds.md">Seven exceptions at the sixth term</a></strong></p>
<p>Grow a sequence from zero by taking the least larger integer that allows at most g representations of each sum of h terms. Ignore order and allow repeated terms. As h increases, when does the sixth positive term divided by h⁵ converge?</p>
<p>The normalized sixth term converges exactly for g equal to 1, 2, 3, 8, 10, 11 or 20. At every other positive multiplicity there are two distinct subsequential limits.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-choice/paper.pdf"><img src="solves/greedy-choice/preview.png" alt="First page of The Cost of a Greedy Choice in a Bₕ[g] Sequence" width="480"></a>
<p><strong><a href="solves/greedy-choice/paper.pdf">The Cost of a Greedy Choice in a Bₕ[g] Sequence</a></strong><br>
Preprint v2 · <a href="solves/greedy-choice/README.md">Computational verification</a> · <a href="https://hexagonmath.org/2612.04724v2">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-choice-bh-sequences">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/greedy-choice.md">When waiting one extra step pays</a></strong></p>
<p>Allow at most g unordered representations of each sum of h terms, with repetition. Does choosing the least legal integer each time maximize the sum of 1/(a + 1) over the sequence?</p>
<p>For every fixed g of at least two, the greedy rule loses on arithmetic progressions of orders. On some progressions, increasing the fourth positive term by one can beat every continuation of the greedy prefix.</p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/selective-policy-observation/paper.pdf"><img src="solves/selective-policy-observation/preview.png" alt="First page of The cost of sharing a completion across missing coordinates" width="480"></a>
<p><strong><a href="solves/selective-policy-observation/paper.pdf">The cost of sharing a completion across missing coordinates</a></strong><br>
Preprint v1 · <a href="solves/selective-policy-observation/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.sharing-completion-missing-coordinates">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/shared-completion-rectangles.md">Two blanks and a missing lookup</a></strong></p>
<p>A partially filled grid admits many ways to complete the entries. Charge a nonconstant line its length. How much extra cost can arise when every direction must use the same completion?</p>
<p>Four totals give the exact binary answer on any rectangle. For n rows and m columns, both at least two, the largest possible extra cost is nm if the dimensions have a common factor greater than one. Otherwise it is nm − 1. A separate comparison certifies 101 extra lookups across 166 finite grids.</p>
<p><a href="solves/selective-policy-observation/citation.bib">BibTeX</a> · <a href="solves/selective-policy-observation/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/proofmesh-geometry/paper.pdf"><img src="solves/proofmesh-geometry/preview.png" alt="First page of Sharp row bounds for contact times of translating simplices" width="480"></a>
<p><strong><a href="solves/proofmesh-geometry/paper.pdf">Sharp row bounds for contact times of translating simplices</a></strong><br>
Preprint v1 · <a href="solves/proofmesh-geometry/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.contact-times-translating-simplices">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/sharp-contact-supports.md">A collision between frames</a></strong></p>
<p>Two simplices translate relative to one another. In a fixed barycentric formulation, how many inequalities suffice to prove the first and last times that two of their points meet a coordinatewise tolerance?</p>
<p>In dimension d, one endpoint can require 2d + 1 rows. Certifying both together can require 4d + 2. Proving the window empty can require 2d + 2. Rational examples attain all three bounds, even for exact contact. The counts depend on which constraints are included.</p>
<p><a href="solves/proofmesh-geometry/citation.bib">BibTeX</a> · <a href="solves/proofmesh-geometry/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/additive-assignment-benchmarks/paper.pdf"><img src="solves/additive-assignment-benchmarks/preview.png" alt="First page of Sharp limits for additive scores on permutation tests" width="480"></a>
<p><strong><a href="solves/additive-assignment-benchmarks/paper.pdf">Sharp limits for additive scores on permutation tests</a></strong><br>
Preprint v1 · <a href="solves/additive-assignment-benchmarks/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.additive-scores-permutation-tests">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/atlas-assignment-ceiling.md">How much can a shortcut get right?</a></strong></p>
<p>One table gives a score for each query and label. Each permutation gets its own adjustment for every label, shared across all queries. We determine the sharp distributional bound for the number of correct answers and the information cost of selecting a table.</p>
<p>A single table attains the longest increasing subsequence bound at every threshold. Two tables attain the union bound through six labels. At seven, the optimum lies between 20,436 and 20,664 of 35,280. We also classify all balanced four-label panels and give exact small designs for incomplete pairwise comparisons.</p>
<p><a href="solves/additive-assignment-benchmarks/citation.bib">BibTeX</a> · <a href="solves/additive-assignment-benchmarks/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/benchmark-measurements/paper.pdf"><img src="solves/benchmark-measurements/preview.png" alt="First page of Rare labels, stopped scores and signs in polynomial products" width="480"></a>
<p><strong><a href="solves/benchmark-measurements/paper.pdf">Rare labels, stopped scores and signs in polynomial products</a></strong><br>
Preprint v1 · <a href="solves/benchmark-measurements/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.marked-labels-stopped-scores-polynomial-products">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/evaluation-rare-labels.md">What did the test actually tell us?</a></strong></p>
<p>A random map sends M inputs to M boxes. Every two inputs land independently and uniformly. A separate experiment marks boxes with three-wise independence. We determine the limiting minimum chance of hitting a mark, bound the finite error and describe the maps that approach the minimum. Two further examples concern early stopping and signed polynomial products.</p>
<p>The limiting hit probability reaches one half at an expected 1.5 marks. The optimal occupancy pattern changes at 23/14. For a 17-of-20 stopping rule, an explicit pair of populations requires 83,159 records to tell apart with 75% accuracy. Five random signed products suffice to identify every fixed wrap sign with probability above 95%.</p>
<p><a href="solves/benchmark-measurements/citation.bib">BibTeX</a> · <a href="solves/benchmark-measurements/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/consecutive-interval-lcms/paper.pdf"><img src="solves/consecutive-interval-lcms/preview.png" alt="First page of Separation and prime powers in disjoint blocks with equal least common multiples" width="480"></a>
<p><strong><a href="solves/consecutive-interval-lcms/paper.pdf">Separation and prime powers in disjoint blocks with equal least common multiples</a></strong><br>
Preprint v1 · <a href="solves/consecutive-interval-lcms/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05245v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.disjoint-blocks-equal-least-common-multiples">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/interval-lcm-height.md">How far apart must two equal LCMs be?</a></strong></p>
<p>Suppose two disjoint blocks of k consecutive positive integers have equal least common multiples. A computational argument gives a distance of at least 17k + 2 between their starts. Every fraction s/t between the smallest and largest cross-block ratios, written in lowest terms with the later number above the earlier one, must have s + t at least 19.</p>
<p>The key step removes the terms that match exactly after scaling. The remaining product retains a factorial bound. Fourteen Lean modules check the arithmetic reduction. Two finite implementations agree. The estimates about primes and the executable computations are external inputs. The general conjecture remains open.</p>
<p><a href="solves/consecutive-interval-lcms/citation.bib">BibTeX</a> · <a href="solves/consecutive-interval-lcms/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/efl-thirteen-points/paper.pdf"><img src="solves/efl-thirteen-points/preview.png" alt="First page of A cyclic pair coloring for every linear space on thirteen points" width="480"></a>
<p><strong><a href="solves/efl-thirteen-points/paper.pdf">A cyclic pair coloring for every linear space on thirteen points</a></strong><br>
Preprint v1 · <a href="solves/efl-thirteen-points/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05255v1">Hexagon preprint</a> · <a href="solves/efl-thirteen-points/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.cyclic-pair-coloring-thirteen-points">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/efl-thirteen-cyclic.md">Thirteen colors for thirteen points</a></strong></p>
<p>Every pairwise balanced design on thirteen points admits a numbering modulo thirteen such that each two-point block can be colored by the sum of its labels. The larger blocks can use the same thirteen colors without any repeated color at a point. This gives a computational proof of the thirteen-point case of Erdős–Faber–Lovász.</p>
<p>The program checked a coloring on all 8,764,098,353 design classes and balanced extension and deletion counts in 482 cells. A separate two-point extension calculation reproduced the labeled total. Twelve Lean modules verify the reduction, conditional transfer and a signed matching identity. The enumerations run outside Lean.</p>
<p><a href="solves/efl-thirteen-points/citation.bib">BibTeX</a> · <a href="solves/efl-thirteen-points/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/erdos611-modular-width/paper.pdf"><img src="solves/erdos611-modular-width/preview.png" alt="First page of Sharp power rounding and transversals in graphs of bounded modular width" width="480"></a>
<p><strong><a href="solves/erdos611-modular-width/paper.pdf">Sharp power rounding and transversals in graphs of bounded modular width</a></strong><br>
Preprint v1 · <a href="solves/erdos611-modular-width/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05257v1">Hexagon preprint</a> · <a href="solves/erdos611-modular-width/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.power-rounding-modular-width-transversals">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/erdos611-bounded-modular-width.md">Why the five-cycle changes the answer</a></strong></p>
<p>Among r items of weights below one, a random set can always stay strictly below unit weight and include item j with probability at least 1 − wⱼᵖ for p = log₂(r/(r−1)). This exponent is sharp. For graphs of modular width at most r, both τiᵖ and iτᵖ are at most the graph order, where i is the size of a smallest maximal independent set and τ the minimum number of vertices meeting them all.</p>
<p>Sixteen Lean modules check the packing argument, the sharp exponent and the induction for abstract trees. Two exact computations and matching constructions determine both optimal graph exponents through width nine.</p>
<p><a href="solves/erdos611-modular-width/citation.bib">BibTeX</a> · <a href="solves/erdos611-modular-width/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/prime-field-orderings/paper.pdf"><img src="solves/prime-field-orderings/preview.png" alt="First page of Opposite pairs and distinct partial sums in a prime field" width="480"></a>
<p><strong><a href="solves/prime-field-orderings/paper.pdf">Opposite pairs and distinct partial sums in a prime field</a></strong><br>
Preprint v1 · <a href="solves/prime-field-orderings/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05248v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.opposite-pairs-distinct-partial-sums">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/partial-sums-four-unpaired.md">What a missing opposite tells us</a></strong></p>
<p>A counterexample over an odd prime field reduces to a zero-sum set without increasing its size or its number of unpaired elements. Lin’s constructions give valid orderings for at most four unpaired elements. A determinant bound that counts opposite pairs separately gives the five-unpaired case through size 21 for primes above 600,917.</p>
<p>Six Lean modules cover the reduction, the two-step criterion, a periodic extension lemma and the projected row bound. A separate verifier checked 69,074,944 prime-47 orderings in a specified family.</p>
<p><a href="solves/prime-field-orderings/citation.bib">BibTeX</a> · <a href="solves/prime-field-orderings/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/matching-block-completions/paper.pdf"><img src="solves/matching-block-completions/preview.png" alt="First page of Seven observed cycles admit a small circuit completion" width="480"></a>
<p><strong><a href="solves/matching-block-completions/paper.pdf">Seven observed cycles admit a small circuit completion</a></strong><br>
Preprint v1 · <a href="solves/matching-block-completions/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.observed-cycles-small-circuit-completion">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/matching-blocks-seven-cycle-completion.md">How much can a partial graph tell us?</a></strong></p>
<p>Each shore of a bipartite graph has eight groups of m points. Five perfect matchings leave each row group. In the cyclic family, any prescribed blocks of cycle rank at most seven admit a completion using at most 36m − 1 binary monotone gates when exactly one row and one column are selected.</p>
<p>Four Lean modules check the exchange argument, the conditional filter, reachability and fibre assembly. Two C++ connectivity tests give the same 13 passes. The circuit library and its exhaustive truth tables are checked outside Lean.</p>
<p><a href="solves/matching-block-completions/citation.bib">BibTeX</a> · <a href="solves/matching-block-completions/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/recaman-nineteen/paper.pdf"><img src="solves/recaman-nineteen/preview.png" alt="First page of A 1/38 growth bound for Recamán’s sequence" width="480"></a>
<p><strong><a href="solves/recaman-nineteen/paper.pdf">A 1/38 growth bound for Recamán’s sequence</a></strong><br>
Preprint v1 · <a href="solves/recaman-nineteen/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.recamans-sequence-growth-bound">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/recaman-game-growth.md">A tighter bound on Recamán’s sequence</a></strong></p>
<p>For every N ≥ 0, the terms of Recamán’s sequence satisfy 38a(N) ≤ N² + 464N(⌊√N⌋ + 3). Hence limsup a(N)/N² ≤ 1/38. The argument uses both directions of the rule in Chardine’s game. Subquadratic growth and the general witness conjecture remain open here.</p>
<p>Lean 4.33.1 replayed 24 modules. Seven of 58 audited results, including the growth bound, rely on a native_decide computation that trusts the compiler and runtime. A separate Python check traversed all 59,922 leaves.</p>
<p><a href="solves/recaman-nineteen/citation.bib">BibTeX</a> · <a href="solves/recaman-nineteen/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/proofbox-accounting/paper.pdf"><img src="solves/proofbox-accounting/preview.png" alt="First page of Comparing delayed charges under a budget for extra capacity" width="480"></a>
<p><strong><a href="solves/proofbox-accounting/paper.pdf">Comparing delayed charges under a budget for extra capacity</a></strong><br>
Preprint v1 · <a href="solves/proofbox-accounting/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.delayed-charges-budget-extra-capacity">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/proofbox-ledger.md">How much of an unused budget is really free?</a></strong></p>
<p>Compare two eligibility policies for delayed charges at the same gate capacities. With a baseline and any finite downward-closed family of capacity increases, the maximum difference is attained by concentrating the increase on the gates of a tight cut. For nondecreasing slot prices a matching calculation gives the optimum on each such set.</p>
<p>Four Lean modules check the serialized accounting model and the comparison under cut and attainment hypotheses. Two Python checks test 31,616 matching optima and 61,000 policy comparisons. The flow construction and the matching argument for prices are written proofs.</p>
<p><a href="solves/proofbox-accounting/citation.bib">BibTeX</a> · <a href="solves/proofbox-accounting/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/kursungoz-profiles/paper.pdf"><img src="solves/kursungoz-profiles/preview.png" alt="First page of Log-concavity for component profiles and minor inequalities for growing boxes" width="480"></a>
<p><strong><a href="solves/kursungoz-profiles/paper.pdf">Log-concavity for component profiles and minor inequalities for growing boxes</a></strong><br>
Preprint v1 · <a href="solves/kursungoz-profiles/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.component-profiles-growing-boxes-log-concavity">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/kursungoz-two-components.md">When do growing boxes keep a smooth peak?</a></strong></p>
<p>The coefficients are log-concave for every two-part profile and for one part of size three or four with any number of singletons. The size-four inequalities are strict. For sums of products of d growing q-integers with arbitrary positive offsets, the minor at i and j increases weakly at every growth step when j ≥ (d−1)i.</p>
<p>Twelve Lean modules check the two-part estimates, the rectangular rank comparison, the charge bound and all 32 size-four polynomial cases. A separate rational checker verifies 728 interpolation points. The paper gives the generating function identities and higher-dimensional decomposition.</p>
<p><a href="solves/kursungoz-profiles/citation.bib">BibTeX</a> · <a href="solves/kursungoz-profiles/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/packing-4d-degree13/paper.pdf"><img src="solves/packing-4d-degree13/preview.png" alt="First page of A finite-degree gap and two certificates for lattice packing in dimension four" width="480"></a>
<p><strong><a href="solves/packing-4d-degree13/paper.pdf">A finite-degree gap and two certificates for lattice packing in dimension four</a></strong><br>
Preprint v1 · <a href="solves/packing-4d-degree13/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.finite-degree-lattice-packing-certificates">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/packing-4d-axis-gap.md">How close can one degree get to the lattice density?</a></strong></p>
<p>A finite set of lattice shells gives a uniform positive gap above π²/16 for the Gaussian lattice three-point certificates with a fixed sum-of-squares degree on the coordinate axes. At level 13 the density gap exceeds 1.5 × 10⁻²⁰. At that same level, revised feasible points give the upper bounds 0.616858174837933 and 0.616858081527365, rounded upward.</p>
<p>Six Lean modules check the shell convolution, interpolation, arithmetic and the gap from the retained-shell inequality. Arb verifies 964 and 990 equations with 20 and 25 positive-definite blocks at 768, 896 and 1,024 bits. Both changes are smaller than the paper’s printed precision.</p>
<p><a href="solves/packing-4d-degree13/citation.bib">BibTeX</a> · <a href="solves/packing-4d-degree13/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/flow-direct-lift-threshold/paper.pdf"><img src="solves/flow-direct-lift-threshold/preview.png" alt="First page of Sharp length thresholds for lifting modular flow steps" width="480"></a>
<p><strong><a href="solves/flow-direct-lift-threshold/paper.pdf">Sharp length thresholds for lifting modular flow steps</a></strong><br>
Preprint v1 · <a href="solves/flow-direct-lift-threshold/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.modular-flow-lifting-thresholds">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/flow-shortest-direct-obstruction.md">When a modular flow needs a detour</a></strong></p>
<p>For a nonzero modular flow step of increment c on a cycle C, impose lower bounds t and s on the edge cuts of G and G minus the edges of C. For 3 ≤ c ≤ k − 3 the shortest step without adjacent integer representatives has length 2A(c) + 2A(k − c), where A(j) is the larger of ⌈(k + s)/(j − 2)⌉ and ⌈(k + t)/j⌉. Simple bipartite graphs attain the bound with C induced. With both requirements zero, simple planar cubic graphs also attain it.</p>
<p>At modulus seven and increment three the threshold rises from 22 to 32 when every cut has at least 20 edges, then to 38 if every cut must retain five edges outside the cycle. The obstruction concerns direct adjacency. No claim of disconnectedness follows.</p>
<p><a href="solves/flow-direct-lift-threshold/citation.bib">BibTeX</a> · <a href="solves/flow-direct-lift-threshold/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/arithmetic-graph-211/paper.pdf"><img src="solves/arithmetic-graph-211/preview.png" alt="First page of A period bound for 212-colorings of the arithmetic graph at 211" width="480"></a>
<p><strong><a href="solves/arithmetic-graph-211/paper.pdf">A period bound for 212-colorings of the arithmetic graph at 211</a></strong><br>
Preprint v1 · <a href="solves/arithmetic-graph-211/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.period-bound-arithmetic-graph-colorings">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/arithmetic211-equivariant-exclusion.md">How big would a repeating coloring have to be?</a></strong></p>
<p>Any 212-coloring of the arithmetic graph at 211 that is periodic in the prime exponents has period index at least 846. The color assigned to each residue class is unrestricted. The proof combines packing, projection, a rank map for small gaps and two independent finite searches.</p>
<p>The threshold excludes translation-equivariant colorings and more general periodic assignments with at most 845 residue classes. At order 212 the 169 labels with no prime factor above 59 still fit. The three additional labels with largest prime factor 61 make the assignment impossible. The unrestricted choice between 212 and 213 colors is outside this result.</p>
<p><a href="solves/arithmetic-graph-211/citation.bib">BibTeX</a> · <a href="solves/arithmetic-graph-211/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/fang-subsequences/paper.pdf"><img src="solves/fang-subsequences/preview.png" alt="First page of A linear excess over half for the shortest most frequent binary subsequence" width="480"></a>
<p><strong><a href="solves/fang-subsequences/paper.pdf">A linear excess over half for the shortest most frequent binary subsequence</a></strong><br>
Preprint v1 · <a href="solves/fang-subsequences/README.md">Lean and verification</a> · <a href="solves/fang-subsequences/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.shortest-most-frequent-binary-subsequence">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/fang-shortening.md">When the most frequent subsequence needs more than half</a></strong></p>
<p>There is an explicit 87-letter binary block whose every positive power has all most frequent subsequences longer than 733/1450 of the input. Padding yields the same lower bound for the limit inferior of the largest shortest-mode fraction over binary words. A deletion inequality gives a necessary condition on runs over any alphabet.</p>
<p>The bound controls all occurrences across block boundaries, including ties and different cuts of one output. A finite run count and a second procedure agree on 107,970 outputs for the block. The paper gives a hand proof and makes no optimality claim.</p>
<p><a href="solves/fang-subsequences/citation.bib">BibTeX</a> · <a href="solves/fang-subsequences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/eulerian-matrix-square/paper.pdf"><img src="solves/eulerian-matrix-square/preview.png" alt="First page of Strict interlacing through row 1024 of the squared Eulerian triangle" width="480"></a>
<p><strong><a href="solves/eulerian-matrix-square/paper.pdf">Strict interlacing through row 1024 of the squared Eulerian triangle</a></strong><br>
Preprint v1 · <a href="solves/eulerian-matrix-square/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.squared-eulerian-triangle-interlacing">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/eulerian-square-interlacing-100.md">A gap in the proof at row 352</a></strong></p>
<p>After removing the common factor x, the row polynomials of the ordinary square of the Eulerian triangle have simple negative roots and strictly interlace through row 1,024. A separate proof shows that the midpoint required by Lemma 8.1(2) of Qihang Xie’s December revision does not exist at row 352.</p>
<p>Two integer programs certify 522,753 intervals. The second verifier checks 2,093,060 signs, including both endpoints of each interval and the two outside signs of each row. The midpoint result concerns the argument for all rows. It gives no counterexample to real-rootedness or interlacing.</p>
<p><a href="solves/eulerian-matrix-square/citation.bib">BibTeX</a> · <a href="solves/eulerian-matrix-square/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/balanced-coloring-rows/paper.pdf"><img src="solves/balanced-coloring-rows/preview.png" alt="First page of A quadratic local bound for balanced edge colorings" width="480"></a>
<p><strong><a href="solves/balanced-coloring-rows/paper.pdf">A quadratic local bound for balanced edge colorings</a></strong><br>
Preprint v1 · <a href="solves/balanced-coloring-rows/README.md">Lean and verification</a> · <a href="solves/balanced-coloring-rows/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.balanced-edge-colorings-local-bound">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/erdos617-quartic.md">What one extra point forces in a balanced coloring</a></strong></p>
<p>In a balanced r-coloring every r + 1 vertices see all r colors. Fix one color. If s ≥ 5 and r ≥ 7s(s − 3) + 2, then every sr + 1 vertices contain s + 1 vertices avoiding it. A separate count allows r ≥ 56 at s = 5. The size sr + 1 is sharp for prime powers r in this range.</p>
<p>The sufficient threshold is quadratic in s. The local argument uses a minimum partition and independently enlarges its rows. A separate theorem excludes translation-invariant balanced colorings on a prime layer of size 2r + 1 &lt; p &lt; (r + 1)². The main theorem gives no new global cutoff for Erdős 617.</p>
<p><a href="solves/balanced-coloring-rows/citation.bib">BibTeX</a> · <a href="solves/balanced-coloring-rows/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/erdos556-nine-cycle/paper.pdf"><img src="solves/erdos556-nine-cycle/preview.png" alt="First page of Odd cycles through one more vertex in a recursive coloring" width="480"></a>
<p><strong><a href="solves/erdos556-nine-cycle/paper.pdf">Odd cycles through one more vertex in a recursive coloring</a></strong><br>
Preprint v1 · <a href="solves/erdos556-nine-cycle/README.md">Lean and verification</a> · <a href="solves/erdos556-nine-cycle/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.odd-cycles-recursive-coloring">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/erdos556-standard-extension.md">How many nine-cycles go through the new vertex?</a></strong></p>
<p>Extend the recursive k-color construction with blocks of even size m ≥ 6 by one vertex. After d ≤ m − 2 arbitrary edge deletions, at least binom(m − d, 2) · (m − 2)! monochromatic cycles of length m + 1 pass through the new vertex. The minimum is exact. We classify the corresponding clique deletion sets and give local versions of the bound.</p>
<p>With four blocks of eight, exactly 826,524 labeled extensions attain the minimum of 20,160 nine-cycles. Separately, the Toeplitz threshold is 2^(k − 1)(L − 1) + 1 for odd L ≥ 2^k + 1. The paper gives the graph proofs. Eight Lean modules check components and the explicit nine-cycle certificate. The unrestricted three-color problem at length nine remains open.</p>
<p><a href="solves/erdos556-nine-cycle/citation.bib">BibTeX</a> · <a href="solves/erdos556-nine-cycle/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/erdos555-even-cycles/paper.pdf"><img src="solves/erdos555-even-cycles/preview.png" alt="First page of The exact period of the largest cyclic coloring avoiding an even cycle" width="480"></a>
<p><strong><a href="solves/erdos555-even-cycles/paper.pdf">The exact period of the largest cyclic coloring avoiding an even cycle</a></strong><br>
Preprint v1 · <a href="solves/erdos555-even-cycles/README.md">Lean and verification</a> · <a href="solves/erdos555-even-cycles/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.cyclic-coloring-even-cycle-period">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/erdos555-cyclic-even.md">Why does the extra room repeat every 30 colors?</a></strong></p>
<p>For a fixed even length L, let F(k) be the largest cyclic group admitting a translation-invariant edge coloring with at most k colors and no monochromatic cycle of length L. For every even L ≥ 6 the least period of F(k) − 2k − 1 is half the least common multiple of 1 through L. At length four the correction is zero.</p>
<p>The subgroup criterion gives an exact minimum palette and a count at every palette size. Six Lean modules verify components. The general period proof is in the paper. The unrestricted Ramsey problem remains open.</p>
<p><a href="solves/erdos555-even-cycles/citation.bib">BibTeX</a> · <a href="solves/erdos555-even-cycles/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/connected-coloring-game/paper.pdf"><img src="solves/connected-coloring-game/preview.png" alt="First page of An unbounded cost of connected play in the graph coloring game" width="480"></a>
<p><strong><a href="solves/connected-coloring-game/paper.pdf">An unbounded cost of connected play in the graph coloring game</a></strong><br>
Preprint v1 · <a href="solves/connected-coloring-game/README.md">Lean and verification</a> · <a href="solves/connected-coloring-game/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.connected-play-graph-coloring-game">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/connected-game-corona-gap.md">How much can one rule cost in a coloring game?</a></strong></p>
<p>For any fixed nonempty graph H, there are connected base graphs whose corona with H needs n + 1 colors in connected play while a fixed number depending only on the order of H suffices in ordinary play. Alice starts in both games. The construction adds an unequal number of local neighbors to the two sides of a crown.</p>
<p>The written proof gives both strategies, including a Bob win at each palette from 1 through n. For H with one vertex and n = 61, the resulting graph has 736 vertices. Alice wins the ordinary game with 60 colors. Connected play needs exactly 62. Six Lean modules verify component lemmas. A Python simulator checks sample plays. The complete theorem is proved in the paper.</p>
<p><a href="solves/connected-coloring-game/citation.bib">BibTeX</a> · <a href="solves/connected-coloring-game/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/pair-count-growth/paper.pdf"><img src="solves/pair-count-growth/preview.png" alt="First page of Return barriers for the earlier-pair-counting sequence" width="480"></a>
<p><strong><a href="solves/pair-count-growth/paper.pdf">Return barriers for the earlier-pair-counting sequence</a></strong><br>
Preprint v1 · <a href="solves/pair-count-growth/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.earlier-pair-counting-return-barriers">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/pair-count-return-interval.md">How far must the sequence go before it can return?</a></strong></p>
<p>A term counts pairs of distinct earlier positions whose values sum to its predecessor. A fixed prefix gives a lower bound on the output at any new occurrence of a value. A descending scan finds the greatest lower endpoint of an interval preserved by that test until the sequence exits at the top.</p>
<p>Any future return below 15,667 requires an earlier value of at least 141,395,782. Before either 5 or 9 can occur, a term must reach at least 141,444,400. Lean proves the general results and the 32-term starting check. C++ checks 100 million terms, the two intervals and their endpoints. Infinite avoidance remains open.</p>
<p><a href="solves/pair-count-growth/citation.bib">BibTeX</a> · <a href="solves/pair-count-growth/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/decimal-doubling-cores/paper.pdf"><img src="solves/decimal-doubling-cores/preview.png" alt="First page of Sharp cutoffs for decimal doubling without equal adjacent digits" width="480"></a>
<p><strong><a href="solves/decimal-doubling-cores/paper.pdf">Sharp cutoffs for decimal doubling without equal adjacent digits</a></strong><br>
Preprint v1 · <a href="solves/decimal-doubling-cores/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.decimal-doubling-adjacent-digits-cutoffs">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/decimal-cyclic-cores.md">The first repeated digits arrive on doubling 37</a></strong></p>
<p>How many times can you double a repeating decimal before the first equal neighbors appear? Starting with clean digits, surviving 37 doublings guarantees that they will never appear. For decimals allowed an initial nonrepeating part, the cutoff is 68.</p>
<p>There are 1,048 permanent cyclic survivors in 28 orbits under doubling and rotation. For one-sided expansions, 132,578 points survive. Twelve Lean modules verify the cyclic theorem, both sharp examples, the rational tail reduction and the recurrences. Python and C++ independently check the one-sided count and upper bound.</p>
<p><a href="solves/decimal-doubling-cores/citation.bib">BibTeX</a> · <a href="solves/decimal-doubling-cores/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/two-query-permutation-channels/paper.pdf"><img src="solves/two-query-permutation-channels/preview.png" alt="First page of Sharp information amplification in two-query permutation channels" width="480"></a>
<p><strong><a href="solves/two-query-permutation-channels/paper.pdf">Sharp information amplification in two-query permutation channels</a></strong><br>
Preprint v1 · <a href="solves/two-query-permutation-channels/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.information-amplification-permutation-channels">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/permutation-adaptive-kl.md">When four lookups all lead to zero</a></strong></p>
<p>Read a permutation at a starting address. Use that answer to choose a permutation of addresses and read again. How much information can the separate two-read transcripts carry in total, compared with observing the full permutation once?</p>
<p>The worst relative entropy ratio grows as log n / log log n, with leading constant one. The cyclic rule attains that scale. Its chi-square ratio tends to (3 + √5)/2. Four Lean modules check the star packing, counting and scalar steps of the written proof.</p>
<p><a href="solves/two-query-permutation-channels/citation.bib">BibTeX</a> · <a href="solves/two-query-permutation-channels/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/parity-bruhat/paper.pdf"><img src="solves/parity-bruhat/preview.png" alt="First page of Simultaneous Bruhat comparisons by inserting large letters" width="480"></a>
<p><strong><a href="solves/parity-bruhat/paper.pdf">Simultaneous Bruhat comparisons by inserting large letters</a></strong><br>
Preprint v1 · <a href="solves/parity-bruhat/README.md">Lean and verification</a> · <a href="solves/parity-bruhat/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.simultaneous-bruhat-comparisons-insertion">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/bruhat-poset-completion.md">How many extra letters make the whole chain work?</a></strong></p>
<p>Fix a permutation of m letters at each vertex of a finite partial order. Insert the same k new largest letters into each word, preserving its old order. How small can k be if all required Bruhat comparisons must hold at once?</p>
<p>For m ≥ 3 and a longest chain of L ≥ 1 steps, the sharp worst case is L(m − 2) + 1. At m = 2 it is the ceiling of L/2. For a given assignment, the solver returns earliest placements and a sequence of rank inequalities witnessing optimality. Four Lean modules check key implications.</p>
<p><a href="solves/parity-bruhat/citation.bib">BibTeX</a> · <a href="solves/parity-bruhat/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/markstrom-covers/paper.pdf"><img src="solves/markstrom-covers/preview.png" alt="First page of Rooted power-of-two cycles in covers of the Markström graph" width="480"></a>
<p><strong><a href="solves/markstrom-covers/paper.pdf">Rooted power-of-two cycles in covers of the Markström graph</a></strong><br>
Preprint v1 · <a href="solves/markstrom-covers/README.md">Lean and verification</a> · <a href="solves/markstrom-covers/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.rooted-power-two-cycles-markstrom-covers">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/markstrom-abelian-sharp.md">A short cycle through every vertex</a></strong></p>
<p>In any abelian voltage cover of the 24-vertex Markström graph, every vertex lies on a simple cycle of length 8, 16 or 32. A connected five-sheet example needs 32. The proof allows infinite groups and torsion.</p>
<p>The eight root cases use 737 nodes. Lean checks the voltage implications, and Python checks the graph witnesses. With arbitrary permutations of three sheets, 16-cycles meet at least 17 of the 24 fibers, sharply. For cyclic lifts on five or seven sheets, exactly two and fourteen graph types respectively avoid 4-, 8- and 16-cycles.</p>
<p><a href="solves/markstrom-covers/citation.bib">BibTeX</a> · <a href="solves/markstrom-covers/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/triangle-free-cut-obstructions/paper.pdf"><img src="solves/triangle-free-cut-obstructions/preview.png" alt="First page of Edge bipartization in small triangle-free graphs and in Mycielski cycles" width="480"></a>
<p><strong><a href="solves/triangle-free-cut-obstructions/paper.pdf">Edge bipartization in small triangle-free graphs and in Mycielski cycles</a></strong><br>
Preprint v1 · <a href="solves/triangle-free-cut-obstructions/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.edge-bipartization-triangle-free-graphs">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/triangle-free-census-ten.md">When the hardest cut needs a fourth color</a></strong></p>
<p>How many edges must you remove from a triangle-free graph so that two colors suffice? I classified all maximizers up to relabeling through 21 vertices and proved when a third color can repair a nearly perfect cut.</p>
<p>At orders 14 and 19 the maxima are 7 and 13. All six extremizers at these orders need four colors. At 15 and 20 the unique maximizers are balanced blow-ups of a pentagon. The C++ search and Python checks are separate from the four Lean modules. A proposed route to the square-root case of Erdős 74 fails because its blocks would be four-colorable.</p>
<p><a href="solves/triangle-free-cut-obstructions/citation.bib">BibTeX</a> · <a href="solves/triangle-free-cut-obstructions/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/erdos-tree-orders/paper.pdf"><img src="solves/erdos-tree-orders/preview.png" alt="First page of The vertex formulation of Erdős problem 580 at orders 28 through 33" width="480"></a>
<p><strong><a href="solves/erdos-tree-orders/paper.pdf">The vertex formulation of Erdős problem 580 at orders 28 through 33</a></strong><br>
Preprint v1 · <a href="solves/erdos-tree-orders/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.erdos-problem-580-vertex-formulation">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/tree-vertex-32-33.md">Fitting a tree by leaving out one vertex</a></strong></p>
<p>If at least half the vertices of a graph have degree at least half its order, must it contain every tree on at most half as many vertices? I give a computer-assisted proof for graphs on 28 through 33 vertices. Copies may have extra edges.</p>
<p>Two generators agree on 30,220 tree types. All 21,805 remaining tree and cycle cases close. Lean checks the extension and counting lemmas. The finite search runs in Python and C++. The unrestricted problem and the stronger bound on tree edges are outside this result.</p>
<p><a href="solves/erdos-tree-orders/citation.bib">BibTeX</a> · <a href="solves/erdos-tree-orders/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/trifferent-asymptotic-estimates/paper.pdf"><img src="solves/trifferent-asymptotic-estimates/preview.png" alt="First page of Independent sampling from sparse ternary linear blocks" width="480"></a>
<p><strong><a href="solves/trifferent-asymptotic-estimates/paper.pdf">Independent sampling from sparse ternary linear blocks</a></strong><br>
Preprint v1 · <a href="solves/trifferent-asymptotic-estimates/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.sparse-ternary-linear-blocks">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/trifferent-graph-sampling.md">When four columns are enough</a></strong></p>
<p>Sample three independent words of a linear ternary code. When every column uses at most two coordinates in a basis of columns, the probability of missing a rainbow is at least (5/9)^(n/2). Only sums of tetracodes attain equality.</p>
<p>A signed graph argument handles arbitrarily many rows. An independent enumeration proves the inequality for every generator of rank at most four. The general higher-rank question is open in this work.</p>
<p><a href="solves/trifferent-asymptotic-estimates/citation.bib">BibTeX</a> · <a href="solves/trifferent-asymptotic-estimates/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/three-binomial-cube-multiplicities/paper.pdf"><img src="solves/three-binomial-cube-multiplicities/preview.png" alt="First page of High multiplicity in sums of three cubed binomials" width="480"></a>
<p><strong><a href="solves/three-binomial-cube-multiplicities/paper.pdf">High multiplicity in sums of three cubed binomials</a></strong><br>
Preprint v1 · <a href="solves/three-binomial-cube-multiplicities/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.multiplicity-three-cubed-binomials">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/binomial-cubes-one-vanishing.md">How flat can three cubes be?</a></strong></p>
<p>A sum of three cubed binomials can vanish to order seven at one positive root. I study what an order-eight example would require. In the five-exponent case only finitely many normalized shapes can work, and the span must exceed one million.</p>
<p>Lean proves that order eight or higher requires three nonzero input values with distinct normalized derivatives. Exact computations give the sharp bound seven through span 65. The general polynomial question remains open.</p>
<p><a href="solves/three-binomial-cube-multiplicities/citation.bib">BibTeX</a> · <a href="solves/three-binomial-cube-multiplicities/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/riffle-width-restrictions/paper.pdf"><img src="solves/riffle-width-restrictions/preview.png" alt="First page of A quadratic lower bound for polynomial reads in two-block riffle rank" width="480"></a>
<p><strong><a href="solves/riffle-width-restrictions/paper.pdf">A quadratic lower bound for polynomial reads in two-block riffle rank</a></strong><br>
Preprint v1 · <a href="solves/riffle-width-restrictions/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.polynomial-reads-riffle-rank">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/riffle-univariate-arbitrary-basis.md">Can a change of coordinates save a sample?</a></strong></p>
<p>A two-block equality test shares a list of polynomial samples. Each use contributes a matrix of rank at most one. How short can the list be if the n requested coordinates are allowed to change?</p>
<p>Every choice of basis needs at least n(n+1)/2 polynomial reads over any field. The bound is exact over the rationals for even n and for n = 3. The paper proves the reduction in writing. Lean checks the dimension argument under explicit hypotheses and a six-read example.</p>
<p><a href="solves/riffle-width-restrictions/citation.bib">BibTeX</a> · <a href="solves/riffle-width-restrictions/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/ten-input-graph-restrictions/paper.pdf"><img src="solves/ten-input-graph-restrictions/preview.png" alt="First page of Exact circuit sizes on every restriction of three graph functions" width="480"></a>
<p><strong><a href="solves/ten-input-graph-restrictions/paper.pdf">Exact circuit sizes on every restriction of three graph functions</a></strong><br>
Preprint v1 · <a href="solves/ten-input-graph-restrictions/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.graph-functions-restricted-circuit-complexity">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/edge-function-all-restrictions.md">What one fixed input can save</a></strong></p>
<p>Select vertices of a graph and ask whether both ends of an edge are selected. For three ten-vertex graphs I determine the exact circuit size after any partial assignment. One formula covers all 177,147 cases.</p>
<p>Fixing one or more inputs leaves maxima of 14, 15 and 15 gates. Lean certifies 446 restricted lower bounds and a further nine-vertex calculation. A Python verifier checks the reductions to 168 graphs.</p>
<p><a href="solves/ten-input-graph-restrictions/citation.bib">BibTeX</a> · <a href="solves/ten-input-graph-restrictions/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/sharing-and-feedback-rank/paper.pdf"><img src="solves/sharing-and-feedback-rank/preview.png" alt="First page of Two ranks from the wiring of a circuit with feedback" width="480"></a>
<p><strong><a href="solves/sharing-and-feedback-rank/paper.pdf">Two ranks from the wiring of a circuit with feedback</a></strong><br>
Preprint v1 · <a href="solves/sharing-and-feedback-rank/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.circuit-feedback-rank-rectangle-covers">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/sharing-rank-orientations.md">Two ways to trace a circuit backwards</a></strong></p>
<p>The zero entries of a circuit’s universal matrix can be covered optimally by tracing one arm of each gate. Allowing both arms gives its zero-indicator rank over any field. The two counts also give exact maxima for formulas with a fixed number of roots.</p>
<p>At a feedback cost of k ≥ 3, the largest field rank requiring more than k ordinary gates is 3ᵏ − 4. Lean checks the rank and threshold results. The exact cost comparison and the forest argument have written proofs.</p>
<p><a href="solves/sharing-and-feedback-rank/citation.bib">BibTeX</a> · <a href="solves/sharing-and-feedback-rank/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/erdos307-reciprocal-primes/paper.pdf"><img src="solves/erdos307-reciprocal-primes/preview.png" alt="First page of Two restrictions on products of prime reciprocal sums" width="480"></a>
<p><strong><a href="solves/erdos307-reciprocal-primes/paper.pdf">Two restrictions on products of prime reciprocal sums</a></strong><br>
Preprint v1 · <a href="solves/erdos307-reciprocal-primes/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05251v1">Hexagon preprint</a> · <a href="solves/erdos307-reciprocal-primes/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.prime-reciprocal-sums-restrictions">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/erdos307-bounded-pair-sector.md">When the largest prime cannot rescue the sum</a></strong></p>
<p>If two prime reciprocal sums multiply to one and the union contains 60 primes, the 59 smallest already have reciprocal sum greater than two. A separate parity certificate gives a lower bound of 1,414 primes when every prime is odd.</p>
<p>Rust and Python agree on the eight final supports in the bounded case. All fail an exact residue test. Lean proves the algebraic bounds and the all-odd result, which uses eight compiler-backed checks. General existence remains open here.</p>
<p><a href="solves/erdos307-reciprocal-primes/citation.bib">BibTeX</a> · <a href="solves/erdos307-reciprocal-primes/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/hybrid-binding-composition/paper.pdf"><img src="solves/hybrid-binding-composition/preview.png" alt="First page of Binding in hybrid key encapsulation with an exposed seed" width="480"></a>
<p><strong><a href="solves/hybrid-binding-composition/paper.pdf">Binding in hybrid key encapsulation with an exposed seed</a></strong><br>
Preprint v1 · <a href="solves/hybrid-binding-composition/README.md">Lean and verification</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/hybrid-seeded-field-selection.md">What a generation seed reveals</a></strong></p>
<p>For a fixed choice of ciphertext fields and an exposed master seed, full inclusion gives a universal binding guarantee in a specified class of combiners. Every proper choice has a counterexample when the ingredients may be designed together. A separate calculation gives the exact overlap probability for independent components.</p>
<p>Eight Lean files check finite steps and an enumerator checks nine examples. The computational reductions are written arguments. The counterexample concerns a class of models and makes no finding about a deployed system.</p>
<p><a href="solves/hybrid-binding-composition/citation.bib">BibTeX</a> · <a href="solves/hybrid-binding-composition/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/verifier-local-products/paper.pdf"><img src="solves/verifier-local-products/preview.png" alt="First page of Adaptive search for local witnesses at equal query budgets" width="480"></a>
<p><strong><a href="solves/verifier-local-products/paper.pdf">Adaptive search for local witnesses at equal query budgets</a></strong><br>
Preprint v1 · <a href="solves/verifier-local-products/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.adaptive-search-local-witnesses">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/verifier-fractional-local-product.md">What does it cost to choose the next question?</a></strong></p>
<p>A classical search reads independent coordinates and chooses local tests with disjoint supports. Their expected product is at most exp(P/e) times the product of the best individual expectations at the same query budget. Only the P adaptive queries before the final fixed batch count toward the loss.</p>
<p>Seven Lean files check parts of the inequalities and reductions. The two scripts test 300 extended trees, 12 couplings and 120 cases at equal budgets. The oracle simulation and the applications are written proofs.</p>
<p><a href="solves/verifier-local-products/citation.bib">BibTeX</a> · <a href="solves/verifier-local-products/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/reduced-six-term-roots/paper.pdf"><img src="solves/reduced-six-term-roots/preview.png" alt="First page of Three positive roots in a six-term reduction" width="480"></a>
<p><strong><a href="solves/reduced-six-term-roots/paper.pdf">Three positive roots in a six-term reduction</a></strong><br>
Preprint v1 · <a href="solves/reduced-six-term-roots/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.positive-roots-six-term-reduction">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/six-term-sharp-three-roots.md">When can six terms give five roots?</a></strong></p>
<p>A six-term reduction has at most three positive roots counting multiplicity whenever a &gt; 2, 12(b − 2) ≥ 11(a − 2) and the offset and scale are positive. Large positive values of the linear coefficient parameter attain three. An example outside the range gives five.</p>
<p>Lean checks a restricted exclusion and Wronskian lemmas. The full multiplicity argument uses a written proof and two exact calculations covering 95 boxes and 12,586 strata.</p>
<p><a href="solves/reduced-six-term-roots/citation.bib">BibTeX</a> · <a href="solves/reduced-six-term-roots/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/tree-packing-theta/paper.pdf"><img src="solves/tree-packing-theta/preview.png" alt="First page of A Gaussian mass cutoff for the root lattice" width="480"></a>
<p><strong><a href="solves/tree-packing-theta/paper.pdf">A Gaussian mass cutoff for the root lattice</a></strong><br>
Preprint v1 · <a href="solves/tree-packing-theta/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05238v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.gaussian-mass-cutoff-root-lattice">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/lattice-normalized-root-threshold.md">What the shortest lattice vectors miss</a></strong></p>
<p>For the root lattice of integer vectors with N coordinates summing to zero, the Gaussian mass reaches 3/2 at a rescaled parameter tending to 0.6688795767. A convergent expansion gives the next two terms in 1/N. A tree-packing argument gives a separate bound for weighted graphs.</p>
<p>The series expansion and lattice proofs are written arguments. Lean checks a product remainder and the Bernoulli endpoint. Rational computations bracket five finite cutoffs through N = 100,000.</p>
<p><a href="solves/tree-packing-theta/citation.bib">BibTeX</a> · <a href="solves/tree-packing-theta/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/pigeonhole-rup/paper.pdf"><img src="solves/pigeonhole-rup/preview.png" alt="First page of Minimal first clauses in pigeonhole RUP proofs" width="480"></a>
<p><strong><a href="solves/pigeonhole-rup/paper.pdf">Minimal first clauses in pigeonhole RUP proofs</a></strong><br>
Preprint v1 · <a href="solves/pigeonhole-rup/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.pigeonhole-rup-minimal-clauses">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/php-rup-staircases.md">What can the first clause rule out?</a></strong></p>
<p>For m pigeons and n holes with m &gt; n ≥ 3, every minimal first RUP clause other than a collision consists of pinned holes and nested bans. The maximum width is n(n−1)/2. With one extra pigeon, dividing the count by n!(n+1)! gives a limit near 1.66807.</p>
<p>Lean checks the 14- and 16-step traces, the two stopping tests and the width inequalities. The classification and asymptotic count have written proofs. The exact shortest length remains undetermined here.</p>
<p><a href="solves/pigeonhole-rup/citation.bib">BibTeX</a> · <a href="solves/pigeonhole-rup/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/pigeonhole-resolution/paper.pdf"><img src="solves/pigeonhole-resolution/preview.png" alt="First page of How many collision axioms must resolution reuse?" width="480"></a>
<p><strong><a href="solves/pigeonhole-resolution/paper.pdf">How many collision axioms must resolution reuse?</a></strong><br>
Preprint v1 · <a href="solves/pigeonhole-resolution/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.collision-axioms-resolution-reuse">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/php-resolution-reuse-density.md">Which pigeonhole rules must a proof use twice?</a></strong></p>
<p>In any non-tautological DAG-resolution refutation for n+1 pigeons and n ≥ 4 holes, every five rows and four columns contain a repeated collision input. Counting five-cliques gives a lower bound of 1/4 − O(1/n) on the fraction of distinct collision inputs used at least twice.</p>
<p>Lean checks the local countermodel, capacity arithmetic and density implication under the stated hypotheses. The proof of the covering property and the schedule count are written arguments. The 130-line question remains open here.</p>
<p><a href="solves/pigeonhole-resolution/citation.bib">BibTeX</a> · <a href="solves/pigeonhole-resolution/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/six-set-packings/paper.pdf"><img src="solves/six-set-packings/preview.png" alt="First page of Ten-block stability of a six-set packing on 58 points" width="480"></a>
<p><strong><a href="solves/six-set-packings/paper.pdf">Ten-block stability of a six-set packing on 58 points</a></strong><br>
Preprint v1 · <a href="solves/six-set-packings/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.six-set-packing-stability-58-points">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/packing-six-exchanges.md">How much of a 99-block packing must change?</a></strong></p>
<p>Two exhaustive searches show that every packing of at least 99 six-sets on the same 58 points sharing 89 or more blocks with Boisclair’s example equals the original. The search uses its symmetries to fix one new block. The replacements may break every symmetry.</p>
<p>The exchange bound is computational. Lean verifies the reduction and structural restrictions on 56 to 58 points. The minimum order for 100 blocks remains between 56 and 59 in this work.</p>
<p><a href="solves/six-set-packings/citation.bib">BibTeX</a> · <a href="solves/six-set-packings/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/path-word-supercongruences/paper.pdf"><img src="solves/path-word-supercongruences/preview.png" alt="First page of Sharp divisibility for shifted coefficients of a path determinant" width="480"></a>
<p><strong><a href="solves/path-word-supercongruences/paper.pdf">Sharp divisibility for shifted coefficients of a path determinant</a></strong><br>
Preprint v1 · <a href="solves/path-word-supercongruences/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05253v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.shifted-coefficients-path-determinant">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/path-words-singular-runs.md">When five neighboring pairs save a factor of five</a></strong></p>
<p>In the reciprocal determinant of a path with loops, shift selected indices down by one. A run of length 2 modulo 3 is singular. Link successive singular runs across a single unshifted site. A chain of b such runs contributes exactly b − ⌊b/p⌋ to the minimum p-adic valuation over positive multiplicity vectors. The contributions add over chains.</p>
<p>Lean verifies the chain estimate from local hypotheses, the forced digit and an unshifted tower. The sharp examples, matrix estimates and relative cubic congruence for each supported block are proved on paper. Exact checks cover 3,832 short witnesses and 42 longer cases.</p>
<p><a href="solves/path-word-supercongruences/citation.bib">BibTeX</a> · <a href="solves/path-word-supercongruences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/reflected-triangle-periods/paper.pdf"><img src="solves/reflected-triangle-periods/preview.png" alt="First page of Exact dyadic periods for a normalized Euler convolution" width="480"></a>
<p><strong><a href="solves/reflected-triangle-periods/paper.pdf">Exact dyadic periods for a normalized Euler convolution</a></strong><br>
Preprint v1 · <a href="solves/reflected-triangle-periods/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.dyadic-periods-euler-convolution">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/reflected-triangle-dyadic-periods.md">When each extra bit doubles the period</a></strong></p>
<p>For A386381, put B(m) = a(2m + 2)/4ᵐ. Its least period modulo 2ᵏ is 2^max(2,k) for every k ≥ 1. The sequence extends to a continuously differentiable function on the 2-adic integers, with two residue classes on which it preserves distances.</p>
<p>Lean proves the period and slope estimates from the initial terms and coefficient congruences. The recurrence, coefficient analysis and interpolation are written proofs. Direct checks run through m = 2,048.</p>
<p><a href="solves/reflected-triangle-periods/citation.bib">BibTeX</a> · <a href="solves/reflected-triangle-periods/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/ordinary-ladder-positivity/paper.pdf"><img src="solves/ordinary-ladder-positivity/preview.png" alt="First page of Realizing sink distributions by paths of cliques" width="480"></a>
<p><strong><a href="solves/ordinary-ladder-positivity/paper.pdf">Realizing sink distributions by paths of cliques</a></strong><br>
Preprint v1 · <a href="solves/ordinary-ladder-positivity/README.md">Lean and verification</a> · <a href="solves/ordinary-ladder-positivity/reading-2026-12-26.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.sink-distributions-paths-cliques">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/clique-path-inverse-sink-law.md">Building a graph from its sink probabilities</a></strong></p>
<p>Replace each point of a path by a clique and join neighboring cliques completely. A rational probability polynomial of degree k occurs as the sink law of a uniform acyclic orientation exactly when its roots are simple, one is zero and the rest are negative. Both 2k − 1 and 2k columns work.</p>
<p>Lean checks the rational reconstruction identities and a coloring transfer. The interlacing and graph arguments are written proofs. Direct counts cover 97,629 orientations and the inverse construction passes 3,279 round-trip tests.</p>
<p><a href="solves/ordinary-ladder-positivity/citation.bib">BibTeX</a> · <a href="solves/ordinary-ladder-positivity/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/connected-omission-extrema/paper.pdf"><img src="solves/connected-omission-extrema/preview.png" alt="First page of The second connected-map count near a star of omitted arcs" width="480"></a>
<p><strong><a href="solves/connected-omission-extrema/paper.pdf">The second connected-map count near a star of omitted arcs</a></strong><br>
Preprint v1 · <a href="solves/connected-omission-extrema/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.connected-map-count-omitted-arcs">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/connected-functions-second-gap.md">Which forbidden arrows cost the fewest connected maps?</a></strong></p>
<p>Each vertex forbids itself and one more target. When at least n − 3 vertices forbid the same target, the paper gives the exact second connected-map count and all shapes attaining it. The same shapes come second without that restriction for 5 ≤ n ≤ 15 and, using Mapika’s estimate, for n ≥ 10¹⁴.</p>
<p>Lean verifies the comparison and tie cases from the counting formulas. An independent enumeration covers 654,286 shapes over orders 3 to 15. The unrestricted second value at orders 16 through 10¹⁴ − 1 is left open.</p>
<p><a href="solves/connected-omission-extrema/citation.bib">BibTeX</a> · <a href="solves/connected-omission-extrema/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/witnessed-rise-bound/paper.pdf"><img src="solves/witnessed-rise-bound/preview.png" alt="First page of A six-fifths bound for witnessed rises and the growth of Recamán’s sequence" width="480"></a>
<p><strong><a href="solves/witnessed-rise-bound/paper.pdf">A six-fifths bound for witnessed rises and the growth of Recamán’s sequence</a></strong><br>
Preprint v1 · <a href="solves/witnessed-rise-bound/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.witnessed-rises-recaman-sequence-growth">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/recaman-witnessed-rises.md">How far can Recamán’s sequence climb?</a></strong></p>
<p>In any finite walk with unit steps, the number of witnessed rises is at most six fifths of the number of descents. Chardine’s transfer theorem then gives limsup a(N)/N² ≤ 1/22 for Recamán’s sequence. The sharper one-for-one bound holds when all descent heights are distinct.</p>
<p>Lean checks the reverse search, the distinct-height case and the transfer to Recamán’s sequence. The large search relies on the Lean compiler. An independent C++ program expanded 463,131,062 nodes and agreed at every level with the saved counts.</p>
<p><a href="solves/witnessed-rise-bound/citation.bib">BibTeX</a> · <a href="solves/witnessed-rise-bound/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/debruijn-position-cycle/paper.pdf"><img src="solves/debruijn-position-cycle/preview.png" alt="First page of Single-cycle position maps of binary de Bruijn words at orders 25 to 32" width="480"></a>
<p><strong><a href="solves/debruijn-position-cycle/paper.pdf">Single-cycle position maps of binary de Bruijn words at orders 25 to 32</a></strong><br>
Preprint v1 · <a href="solves/debruijn-position-cycle/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.single-cycle-de-bruijn-position-maps">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/debruijn-position-cycle-32.md">A single orbit through four billion positions</a></strong></p>
<p>For each order from 25 through 32, a cyclic binary word gives a single cycle when each window is read as the next position. Eight exception lists totalling 70,247 bytes specify the words. The largest orbit visits 4,294,967,296 positions.</p>
<p>Two checks agree on every order. Lean proves that the first return suffices, derives the overlap rule and checks an order-three example. The eight large orbits are computations outside Lean.</p>
<p><a href="solves/debruijn-position-cycle/citation.bib">BibTeX</a> · <a href="solves/debruijn-position-cycle/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-seventh-cutoffs/paper.pdf"><img src="solves/greedy-seventh-cutoffs/preview.png" alt="First page of Records and inversions of the seventh term of a greedy additive sequence" width="480"></a>
<p><strong><a href="solves/greedy-seventh-cutoffs/paper.pdf">Records and inversions of the seventh term of a greedy additive sequence</a></strong><br>
Preprint v1 · <a href="solves/greedy-seventh-cutoffs/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-additive-sequence-records-inversions">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/greedy-seventh-records.md">Two increasing lists with infinitely many drops</a></strong></p>
<p>Stone already located the sharp start at h = 92 for the period-300 formula. Separating the inputs into two classes gives two strictly increasing subsequences. Every high input is a record, and the last low record occurs at 2,100. The limiting fraction of inverted pairs is irrational.</p>
<p>Six Lean modules verify the period, cutoffs and record rule on the explicit table. Separate integer checks establish the greedy minimum. The paper proves the inversion asymptotic.</p>
<p><a href="solves/greedy-seventh-cutoffs/citation.bib">BibTeX</a> · <a href="solves/greedy-seventh-cutoffs/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/orthogonal-array-count/paper.pdf"><img src="solves/orthogonal-array-count/preview.png" alt="First page of Binary orthogonal arrays at consecutive strengths" width="480"></a>
<p><strong><a href="solves/orthogonal-array-count/paper.pdf">Binary orthogonal arrays at consecutive strengths</a></strong><br>
Preprint v1 · <a href="solves/orthogonal-array-count/README.md">Lean and verification</a> · <a href="solves/orthogonal-array-count/reading-2026-12-26.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.binary-orthogonal-arrays-consecutive-strengths">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/array-adjacent-strengths.md">When one more column gives one more array</a></strong></p>
<p>For binary orthogonal arrays with d + 2 columns and even strength d, the number of classes at index λ agrees with the count at strength d + 1 and d + 3 columns until λ = 2(d + 3). At and above that index, the extra classes are counted by the higher-strength sequence shifted by 2(d + 3).</p>
<p>The recurrence and the least periods follow from the signed parameters. Direct counts agree for all 520 strength-index pairs tested and all 136 published table entries. Lean checks the four-column odd-index count, the marked gaps and the recurrence on parameter sets.</p>
<p><a href="solves/orthogonal-array-count/citation.bib">BibTeX</a> · <a href="solves/orthogonal-array-count/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/apery-companion-descent/paper.pdf"><img src="solves/apery-companion-descent/preview.png" alt="First page of A balance criterion for binomial digit descent" width="480"></a>
<p><strong><a href="solves/apery-companion-descent/paper.pdf">A balance criterion for binomial digit descent</a></strong><br>
Preprint v1 · <a href="solves/apery-companion-descent/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05249v1">Hexagon preprint</a> · <a href="solves/apery-companion-descent/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.binomial-digit-descent">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/apery-product-balance.md">Two entries that decide every digit</a></strong></p>
<p>For a family of products of five binomial factors and an odd prime p dividing N, two entries decide whether every term obeys digit descent modulo p²ʳ, where r is the exponent of p in N. One exponent must be at least two, and the other four must balance modulo pʳ.</p>
<p>Direct integer tests matched all 11,620 predictions across 28 scales. Lean checks the product algebra. The harmonic divisibility and the connection to the binomial row are proved in the text.</p>
<p><a href="solves/apery-companion-descent/citation.bib">BibTeX</a> · <a href="solves/apery-companion-descent/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/strongly-monotone-partition-masks/paper.pdf"><img src="solves/strongly-monotone-partition-masks/preview.png" alt="First page of Block-minimum masks for strongly monotone set partitions" width="480"></a>
<p><strong><a href="solves/strongly-monotone-partition-masks/paper.pdf">Block-minimum masks for strongly monotone set partitions</a></strong><br>
Preprint v1 · <a href="solves/strongly-monotone-partition-masks/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.block-minimum-masks-set-partitions">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/kurkov-block-minima.md">What the first members of the blocks tell us</a></strong></p>
<p>Mark the minima of the blocks of a strongly monotone partition, leaving out the first minimum. Every binary mask k occurs in exactly b(k) partitions at each size where it fits, with b given by Kurkov’s recurrence.</p>
<p>Three Lean modules verify the deletion bijection, mask recurrence and total count. Exhaustive enumeration agrees on all 1,024 masks at size 11 and gives 20,075 partitions.</p>
<p><a href="solves/strongly-monotone-partition-masks/citation.bib">BibTeX</a> · <a href="solves/strongly-monotone-partition-masks/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/cubic-euler-comparisons/paper.pdf"><img src="solves/cubic-euler-comparisons/preview.png" alt="First page of A divisor convolution for squares of reduced Euler logarithms" width="480"></a>
<p><strong><a href="solves/cubic-euler-comparisons/paper.pdf">A divisor convolution for squares of reduced Euler logarithms</a></strong><br>
Preprint v1 · <a href="solves/cubic-euler-comparisons/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.divisor-convolution-euler-logarithms">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/euler-reduced-log-comparison.md">A divisibility trick that stops at sixth powers</a></strong></p>
<p>A divisor convolution proves a coefficient estimate for squared reduced logarithms at weights two and four, including an odd-denominator variant at weight two. A linear combination of three evaluations rules out the corresponding symmetric polynomial identity at weight six.</p>
<p>Lean verifies all three polynomial identities and the restricted degree-ten obstruction. A separate scan found no failure through index 40,000 at any of the 22 primes from 7 through 97. The excluded prime 5 fails at index 5.</p>
<p><a href="solves/cubic-euler-comparisons/citation.bib">BibTeX</a> · <a href="solves/cubic-euler-comparisons/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/witness-density/paper.pdf"><img src="solves/witness-density/preview.png" alt="First page of The exact exponential rate of witness density in a strip" width="480"></a>
<p><strong><a href="solves/witness-density/paper.pdf">The exact exponential rate of witness density in a strip</a></strong><br>
Preprint v1 · <a href="solves/witness-density/README.md">Lean proofs and scope</a> · <a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&amp;version=1">Palomar</a> · <a href="https://www.alphaxiv.org/abs/2612.witness-density-strip-exponential-rate">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/witness-density-strip-rate.md">How many rises can a narrow walk witness?</a></strong></p>
<p>Every witness window contains two consecutive rises at specific heights. Counting that pair bounds the fraction of rises left unwitnessed from below. AFTD’s construction matches the exponential rate of 3/5.</p>
<p>Lean checks both bounds. The result holds even for arbitrarily long closed walks. Chardine’s conjecture for general walks remains open.</p>
<p><a href="solves/witness-density/citation.bib">BibTeX</a> · <a href="solves/witness-density/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/dyck-path-occurrences/paper.pdf"><img src="solves/dyck-path-occurrences/preview.png" alt="First page of Counting UDUUDU in Dyck paths with ordered forests" width="480"></a>
<p><strong><a href="solves/dyck-path-occurrences/paper.pdf">Counting UDUUDU in Dyck paths with ordered forests</a></strong><br>
Preprint v1 · <a href="solves/dyck-path-occurrences/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.dyck-path-pattern-ordered-forests">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/dyck-uduudu-fixed-column.md">A six-step pattern hidden in a forest</a></strong></p>
<p>For every fixed k, the number of Dyck paths of semilength n containing exactly k occurrences of UDUUDU grows like c₀ λᵏ dⁿ n^(k−3/2) / k!, where d is about 3.882159. A pair of adjacent trees detects each occurrence.</p>
<p>Lean verifies that the two counting equations agree after a change of variable. Two independent calculations give identical counts through semilength 60. The analytic argument for all fixed k is a written proof.</p>
<p><a href="solves/dyck-path-occurrences/citation.bib">BibTeX</a> · <a href="solves/dyck-path-occurrences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/rook-gap-products/paper.pdf"><img src="solves/rook-gap-products/preview.png" alt="First page of Binary gaps and maximal rook placements on a triangle" width="480"></a>
<p><strong><a href="solves/rook-gap-products/paper.pdf">Binary gaps and maximal rook placements on a triangle</a></strong><br>
Preprint v1 · <a href="solves/rook-gap-products/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.binary-gaps-maximal-rook-placements">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/rook-gap-coefficient-comparison.md">How binary gaps count maximal rook placements</a></strong></p>
<p>A binary recurrence and a triangular rook board give two counts by weighted gaps. The discrepancy at an odd number of marks cancels the discrepancy at the next even number. The same gap weights give a factorial cube on alternating binary words.</p>
<p>Lean verifies uniqueness of the recurrence, the factorial cube and the formal series cancellation. A separate program checks 16,384 inputs and directly counts maximal placements through side nine. The board correspondence is proved in writing.</p>
<p><a href="solves/rook-gap-products/citation.bib">BibTeX</a> · <a href="solves/rook-gap-products/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/well-mixing-permutations/paper.pdf"><img src="solves/well-mixing-permutations/preview.png" alt="First page of Well-mixing permutations and pairs of Latin squares" width="480"></a>
<p><strong><a href="solves/well-mixing-permutations/paper.pdf">Well-mixing permutations and pairs of Latin squares</a></strong><br>
Preprint v1 · <a href="solves/well-mixing-permutations/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.05254v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.well-mixing-permutations-latin-squares">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/well-mixing-latin-equivalence.md">When two mixing rules are the same</a></strong></p>
<p>A well-mixing permutation is equivalent to a pair of orthogonal Latin squares under independent relabeling and two swaps. For odd prime p, the family (x + y, x + ry) has exactly (p−1)/2 classes. The slopes r and 1/r give the same class.</p>
<p>Lean checks the inverse conditions, the allowed relabelings and the classification within the prime-field family. Direct enumeration verifies orders two through five. At order eleven the family gives five examples and leaves the total open here.</p>
<p><a href="solves/well-mixing-permutations/citation.bib">BibTeX</a> · <a href="solves/well-mixing-permutations/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/abundant-powerful-density/paper.pdf"><img src="solves/abundant-powerful-density/preview.png" alt="First page of A narrow interval for the density of abundant powerful numbers" width="480"></a>
<p><strong><a href="solves/abundant-powerful-density/paper.pdf">A narrow interval for the density of abundant powerful numbers</a></strong><br>
Preprint v1 · <a href="solves/abundant-powerful-density/README.md">Lean and verification</a> · <a href="https://hexagonmath.org/2612.01908v1">Hexagon preprint</a> · <a href="solves/abundant-powerful-density/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.abundant-powerful-numbers-density">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/powerful-abundance-law.md">How often a powerful number is abundant</a></strong></p>
<p>Among the integers in which every prime factor occurs at least twice, the proportion whose proper divisors sum to more than the number itself tends to a limit d. Two integer calculations place d strictly between 0.50727257 and 0.50728145.</p>
<p>At each prime a bound on all remaining contributions lets the calculation discard states far from the threshold. The two implementations use different series and rounding rules. The written proof handles the probability law and tail estimates. Lean checks the counting argument and an antichain lemma.</p>
<p><a href="solves/abundant-powerful-density/citation.bib">BibTeX</a> · <a href="solves/abundant-powerful-density/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/young-odd-polygon-faces/paper.pdf"><img src="solves/young-odd-polygon-faces/preview.png" alt="First page of Young’s polygon dissection for odd primes and orders with no small prime factors" width="480"></a>
<p><strong><a href="solves/young-odd-polygon-faces/paper.pdf">Young’s polygon dissection for odd primes and orders with no small prime factors</a></strong><br>
Preprint v1 · <a href="solves/young-odd-polygon-faces/README.md">Lean and verification</a> · <a href="solves/young-odd-polygon-faces/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.young-polygon-dissection-odd-primes">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/young-odd-polygon-faces.md">When three lines meet in a polygon</a></strong></p>
<p>For N = 2n + 1 sides, Young’s proposed count nN(4n² − 3n + 5)/3 is an upper bound. The computer-assisted proof gives equality for every odd N from 3 to 255 and whenever all prime factors of N exceed 23. This includes every odd prime.</p>
<p>Two programs agree on 120 signed matchings. A separate calculation checks 16,129 finite charts. Lean verifies counting and algebraic lemmas. The geometry and cyclotomic argument are written proofs. Larger odd composites with a prime factor at most 23 remain open here.</p>
<p><a href="solves/young-odd-polygon-faces/citation.bib">BibTeX</a> · <a href="solves/young-odd-polygon-faces/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/fixed-lozenge-differences/paper.pdf"><img src="solves/fixed-lozenge-differences/preview.png" alt="First page of The exact gap in odd columns of triangular lozenge counts" width="480"></a>
<p><strong><a href="solves/fixed-lozenge-differences/paper.pdf">The exact gap in odd columns of triangular lozenge counts</a></strong><br>
Preprint v1 · <a href="solves/fixed-lozenge-differences/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.odd-columns-triangular-lozenge-counts">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/lozenge-attainable-stencils.md">Why the first board matters</a></strong></p>
<p>For k = 2r + 1 lozenges with r ≥ 1, the polynomial for large triangular boards overcounts the tilings at side r by exactly 2ʳ binom(r + 1, 2). At k = 15 every board in two failing finite differences admits a tiling.</p>
<p>Lean checks two finite failures at 15 lozenges. Six counts use native_decide and rely on the compiler. Two integer calculations agree on both residues. The general gap formula has a written proof.</p>
<p><a href="solves/fixed-lozenge-differences/citation.bib">BibTeX</a> · <a href="solves/fixed-lozenge-differences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/mathar-interpolation/paper.pdf"><img src="solves/mathar-interpolation/preview.png" alt="First page of Verifying Mathar’s recurrence for Kimberling’s interpolation sequence" width="480"></a>
<p><strong><a href="solves/mathar-interpolation/paper.pdf">Verifying Mathar’s recurrence for Kimberling’s interpolation sequence</a></strong><br>
Preprint v1 · <a href="solves/mathar-interpolation/README.md">Lean and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.mathar-recurrence-kimberling-interpolation">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/mathar-interpolation-recurrence.md">One false prediction and one true recurrence</a></strong></p>
<p>Kimberling’s interpolation sequence has consecutive ratio tending to 4. Mathar’s four-term recurrence holds starting at index 3. The Lean proof verifies both results and the signed Catalan formula directly from the interpolation data.</p>
<p>The three Lean theorems use the standard axioms. A separate barycentric calculation checks 151 terms in exact rational arithmetic and reproduces the 26 displayed OEIS terms.</p>
<p><a href="solves/mathar-interpolation/citation.bib">BibTeX</a> · <a href="solves/mathar-interpolation/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/cloitre-floor-recurrences/paper.pdf"><img src="solves/cloitre-floor-recurrences/preview.png" alt="First page of Periodic recurrences for Cloitre’s floor equation" width="480"></a>
<p><strong><a href="solves/cloitre-floor-recurrences/paper.pdf">Periodic recurrences for Cloitre’s floor equation</a></strong><br>
Preprint v1 · <a href="solves/cloitre-floor-recurrences/README.md">Lean proofs and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.cloitre-floor-equation-recurrences">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/oeis-a081097-recurrence.md">A repeating rule behind nested floors</a></strong></p>
<p>Cloitre’s equation contains two floor operations. Its positive solutions split into two possible Pell norm classes. For each nonsquare integer m ≥ 2, one period works for affine recurrences of every prescribed order r ≥ 2, including r = m.</p>
<p>Lean checks the increasing enumeration, the periodic rational coefficients and the nonzero coefficient on the oldest term. The order is prescribed. Minimality is a separate question.</p>
<p><a href="solves/cloitre-floor-recurrences/citation.bib">BibTeX</a> · <a href="solves/cloitre-floor-recurrences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/six-row-grid-minima/paper.pdf"><img src="solves/six-row-grid-minima/preview.png" alt="First page of Exact deletion minima for unique Hamiltonian cycles on six-row grids" width="480"></a>
<p><strong><a href="solves/six-row-grid-minima/paper.pdf">Exact deletion minima for unique Hamiltonian cycles on six-row grids</a></strong><br>
Preprint v1 · <a href="solves/six-row-grid-minima/README.md">Lean proofs and verification</a> · <a href="solves/six-row-grid-minima/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.six-row-grid-hamiltonian-cycles">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/six-row-unique-cycle.md">How to leave one loop on a six-row grid</a></strong></p>
<p>Remove as few vertices as possible from a six-row grid so that exactly one cycle visits every remaining vertex. For n ≥ 16 columns the minimum is 2⌊n/5⌋ + 2. A finite certificate also gives all fourteen earlier values starting at n = 2.</p>
<p>Lean checks the lower bound and a matching construction for every length from two onward. A separate program reconstructed all 32,256 transitions. Cycles are counted as undirected edge sets.</p>
<p><a href="solves/six-row-grid-minima/citation.bib">BibTeX</a> · <a href="solves/six-row-grid-minima/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/composition-coefficient-ratios/paper.pdf"><img src="solves/composition-coefficient-ratios/preview.png" alt="First page of Consecutive coefficient ratios for a family of composition series" width="480"></a>
<p><strong><a href="solves/composition-coefficient-ratios/paper.pdf">Consecutive coefficient ratios for a family of composition series</a></strong><br>
Preprint v1 · <a href="solves/composition-coefficient-ratios/README.md">Lean proofs and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.composition-series-coefficient-ratios">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/composition-a251572.md">Why three substitution rules give three different ratios</a></strong></p>
<p>The limit for Hanna’s sequence A251572 is the golden ratio. More generally, for positive α and β, the substitution αx² + βx³ gives limit 1/r when αr + βr² = 1 and r lies strictly between zero and one.</p>
<p>The same proof gives 2 for A251581 and 1 + √2 for A251582. All three limits already occur in the Lean file for A251582. This paper presents the common argument.</p>
<p><a href="solves/composition-coefficient-ratios/citation.bib">BibTeX</a> · <a href="solves/composition-coefficient-ratios/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/three-sector-circulants/paper.pdf"><img src="solves/three-sector-circulants/preview.png" alt="First page of Sharp orders for three-quarters circulant digraphs" width="480"></a>
<p><strong><a href="solves/three-sector-circulants/paper.pdf">Sharp orders for three-quarters circulant digraphs</a></strong><br>
Preprint v1 · <a href="solves/three-sector-circulants/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02286v1">Hexagon preprint</a> · <a href="solves/three-sector-circulants/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.three-quarters-circulant-digraphs">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/three-sector-even-steps.md">How far can two steps take you around a circle?</a></strong></p>
<p>Start at zero on a cyclic group and allow two integer steps. A walk may use either step backwards, provided both coefficients are never negative together. At radius k ≥ 1, the largest group one can cover has order ⌊(9k² + 22k + 9)/8⌋.</p>
<p>Lean verifies the maximum for every radius and the proposed even-radius generators. The classification of all maximizing pairs has a written proof. An independent program checked the exact radii of 1,875 pairs through k = 1,500.</p>
<p><a href="solves/three-sector-circulants/citation.bib">BibTeX</a> · <a href="solves/three-sector-circulants/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partitions-62/paper.pdf"><img src="solves/colored-partitions-62/preview.png" alt="First page of A Wolstenholme-prime obstruction to a colored partition valuation conjecture" width="480"></a>
<p><strong><a href="solves/colored-partitions-62/paper.pdf">A Wolstenholme-prime obstruction to a colored partition valuation conjecture</a></strong><br>
Preprint v1 · <a href="solves/colored-partitions-62/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02706v1">Hexagon preprint</a> · <a href="solves/colored-partitions-62/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.wolstenholme-prime-colored-partition-valuation">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/uz-c62-wolstenholme.md">Why the prime 16,843 changes a partition count</a></strong></p>
<p>For a colored partition sequence studied by Ulas and Żmija, Conjecture 6.2 predicts exactly three factors of p in the difference at index one for the color parameter one. At p = 16,843 the difference is divisible by p⁴.</p>
<p>Lean verifies the counterexample. The paper gives the leading residue for every prime p ≥ 5 in the one-color parameter case.</p>
<p><a href="solves/colored-partitions-62/citation.bib">BibTeX</a> · <a href="solves/colored-partitions-62/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partitions-63/paper.pdf"><img src="solves/colored-partitions-63/preview.png" alt="First page of Classifying one-step congruences for colored partitions" width="480"></a>
<p><strong><a href="solves/colored-partitions-63/paper.pdf">Classifying one-step congruences for colored partitions</a></strong><br>
Preprint v1 · <a href="solves/colored-partitions-63/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02736v1">Hexagon preprint</a> · <a href="solves/colored-partitions-63/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.colored-partitions-one-step-congruences">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/uz-c63-prefix.md">When eight checks settle infinitely many congruences</a></strong></p>
<p>For an odd prime p, positive color parameter m and precision K ≥ 1, the congruence dₘ(pn) ≡ dₘ(n) modulo pᴷ holds for every positive n exactly when it holds through (p − 1)(K − 1). The test depends only on m modulo p to the power K − 1.</p>
<p>Lean verifies the finite criterion and its application to the printed exponent. A separate written formula explains the numerical table in the original paper.</p>
<p><a href="solves/colored-partitions-63/citation.bib">BibTeX</a> · <a href="solves/colored-partitions-63/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partitions-61/paper.pdf"><img src="solves/colored-partitions-61/preview.png" alt="First page of Dilation congruences for colored binary partitions with extra unit colors" width="480"></a>
<p><strong><a href="solves/colored-partitions-61/paper.pdf">Dilation congruences for colored binary partitions with extra unit colors</a></strong><br>
Preprint v1 · <a href="solves/colored-partitions-61/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02731v1">Hexagon preprint</a> · <a href="solves/colored-partitions-61/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.colored-binary-partition-congruences">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/uz-c61-sharpness.md">An extra factor of two at every index</a></strong></p>
<p>Consider partitions into powers of two with 2m colors for unit parts and m colors for larger parts. At m = 15 the difference between the counts at 4n and n is divisible by 2 raised to 7 + ν₂(n) for every positive n. This refutes the proposed sharpness in Conjecture 6.1.</p>
<p>The formal proof covers m = 15. The written proof extends the strict bound to every positive m congruent to 15 modulo 16 and treats the other parity classes.</p>
<p><a href="solves/colored-partitions-61/citation.bib">BibTeX</a> · <a href="solves/colored-partitions-61/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partitions-68/paper.pdf"><img src="solves/colored-partitions-68/preview.png" alt="First page of Unbounded valuations and nonregularity for a colored senary partition sequence" width="480"></a>
<p><strong><a href="solves/colored-partitions-68/paper.pdf">Unbounded valuations and nonregularity for a colored senary partition sequence</a></strong><br>
Preprint v1 · <a href="solves/colored-partitions-68/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02745v1">Hexagon preprint</a> · <a href="solves/colored-partitions-68/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.colored-senary-partitions-valuations-nonregularity">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/uz-c68-six.md">A string of twos in base six</a></strong></p>
<p>Count partitions into powers of six, using six colors for unit parts and five for every other allowed size. The largest exponent r for which 6ʳ divides the count is unbounded. Its sequence is also not 6-regular.</p>
<p>Lean verifies both conclusions at base six and parameter one. The argument leaves the other composite bases and color parameters open.</p>
<p><a href="solves/colored-partitions-68/citation.bib">BibTeX</a> · <a href="solves/colored-partitions-68/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/signed-forbidden-patterns/paper.pdf"><img src="solves/signed-forbidden-patterns/preview.png" alt="First page of A finite equivalence test for signed forbidden patterns" width="480"></a>
<p><strong><a href="solves/signed-forbidden-patterns/paper.pdf">A finite equivalence test for signed forbidden patterns</a></strong><br>
Preprint v1 · <a href="solves/signed-forbidden-patterns/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02737v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.signed-forbidden-patterns-equivalence-test">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/signed-patterns-finite-test.md">When two forbidden lists describe the same graphs</a></strong></p>
<p>A signed pattern can require an edge, forbid it or leave it unspecified. Two finite lists have the same avoidance class on arbitrary simple graphs exactly when they agree on graphs up to the largest pattern size.</p>
<p>Lean checks the finite test and a two-vertex example where the generalized deletion rule leads to two different irreducible lists.</p>
<p><a href="solves/signed-forbidden-patterns/citation.bib">BibTeX</a> · <a href="solves/signed-forbidden-patterns/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/trifferent-codes/paper.pdf"><img src="solves/trifferent-codes/preview.png" alt="First page of Two certificates for trifferent codes" width="480"></a>
<p><strong><a href="solves/trifferent-codes/paper.pdf">Two certificates for trifferent codes</a></strong><br>
Preprint v1 · <a href="solves/trifferent-codes/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02743v1">Hexagon preprint</a> · <a href="https://www.alphaxiv.org/abs/2612.trifferent-codes-certificates">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/trifferent-two-bounded-theta.md">How three words can certify a whole code family</a></strong></p>
<p>A trifferent code separates every three different words in some coordinate using all three symbols. The ordered construction proposed by Amarnani gives 10t words of length 4t + 2 with exactly two occurrences of 2 in each word. A separate unrestricted example gives 30 words at length ten.</p>
<p>The Lean proofs certify both constructions. The length-ten witness gives a lower bound. Its optimality and historical priority are left open.</p>
<p><a href="solves/trifferent-codes/citation.bib">BibTeX</a> · <a href="solves/trifferent-codes/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/rainbow-matching-ten/paper.pdf"><img src="solves/rainbow-matching-ten/preview.png" alt="First page of A rainbow perfect matching on ten vertices with eight spanning colors" width="480"></a>
<p><strong><a href="solves/rainbow-matching-ten/paper.pdf">A rainbow perfect matching on ten vertices with eight spanning colors</a></strong><br>
Preprint v1 · <a href="solves/rainbow-matching-ten/README.md">Lean proofs and verification</a> · <a href="https://hexagonmath.org/2612.02738v1">Hexagon preprint</a> · <a href="solves/rainbow-matching-ten/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.rainbow-perfect-matching-ten-vertices">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong><a href="catalog/records/rainbow-matching-ten-eight.md">Why eight colors force a perfect matching on ten vertices</a></strong></p>
<p>In a simple graph on ten vertices, suppose each vertex touches an edge of every one of eight colors. Five disjoint edges can then be chosen with five different colors.</p>
<p>Lean verifies a reduction to 42 cases and their contradiction certificates. The result covers ten vertices. The question for general even orders is separate.</p>
<p><a href="solves/rainbow-matching-ten/citation.bib">BibTeX</a> · <a href="solves/rainbow-matching-ten/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/greedy-bh-sequences/paper.pdf"><img src="solves/greedy-bh-sequences/preview.png" alt="First page of Eventual quasipolynomiality of the greedy Bₕ sequence" width="480"></a>
<p><strong><a href="solves/greedy-bh-sequences/paper.pdf">Eventual quasipolynomiality of the greedy Bₕ sequence</a></strong><br>
Preprint v1 · <a href="solves/greedy-bh-sequences/README.md">Lean proofs and related work</a> · <a href="https://hexagonmath.org/2612.01603v1">Hexagon preprint</a> · <a href="solves/greedy-bh-sequences/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.greedy-bh-sequence-quasipolynomiality">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong>What the preprint proves</strong></p>
<p>At a <a href="catalog/records/greedy-bh-fixed-position.md">fixed position</a> the degree is determined by the position alone. The <a href="catalog/records/lts-a369818.md">fifth positive term</a> has six quartics and one exception. The <a href="catalog/records/oeis-a369819-sixth.md">sixth</a> follows thirty quintics from h = 11 onward.</p>
<p><a href="solves/greedy-bh-sequences/citation.bib">BibTeX</a> · <a href="solves/greedy-bh-sequences/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/nested-cycle-cuts/paper.pdf"><img src="solves/nested-cycle-cuts/preview.png" alt="First page of Nested cutoffs for one-round cycle coloring" width="480"></a>
<p><strong><a href="solves/nested-cycle-cuts/paper.pdf">Nested cutoffs for one-round cycle coloring</a></strong><br>
Preprint v2 · Partial result · <a href="solves/nested-cycle-cuts/README.md">Proofs and scope</a> · <a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000169&amp;version=1">Palomar</a> · <a href="https://hexagonmath.org/2612.02739v1">Hexagon preprint</a> · <a href="solves/nested-cycle-cuts/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.nested-cutoffs-cycle-coloring">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<p><strong>What the preprint proves</strong></p>
<p>Each vertex sees three random letters. When all three fall in the middle interval, the rule runs again on a smaller alphabet. Giving the two outer intervals different widths and flipping the inner color yields a <a href="catalog/records/cycle-cut-nested-bound.md">stronger lower bound</a>.</p>
<p>Seven bits suffice to beat the <a href="catalog/records/cycle-cut-nested-optimum.md">centered supremum</a>. A separate <a href="catalog/records/shift-cut-alternating-compression.md">compression theorem</a> applies to windows of any length. <a href="https://arxiv.org/abs/2612.26328">Moschovakos</a> later determined the optimum over measurable rules.</p>
<p><a href="solves/nested-cycle-cuts/citation.bib">BibTeX</a> · <a href="solves/nested-cycle-cuts/replay.txt">Lean replay</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/line-fitting-mod-prime/paper.pdf"><img src="solves/line-fitting-mod-prime/preview.png" alt="First page of Integer and rational lines under reduction modulo a prime" width="480"></a>
<p><strong><a href="solves/line-fitting-mod-prime/paper.pdf">Integer and rational lines under reduction modulo a prime</a></strong><br>
<a href="solves/line-fitting-mod-prime/GridIncidence.lean">Lean sources</a> · <a href="solves/line-fitting-mod-prime/README.md">Scope and verification</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/riffle-rank-interpolation/paper.pdf"><img src="solves/riffle-rank-interpolation/preview.png" alt="First page of The two-block riffle-rank exponent in characteristic zero" width="480"></a>
<p><strong><a href="solves/riffle-rank-interpolation/paper.pdf">The two-block riffle-rank exponent in characteristic zero</a></strong><br>
<a href="solves/riffle-rank-interpolation/proof/">Lean sources</a> · <a href="solves/riffle-rank-interpolation/README.md">Scope and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.two-block-riffle-rank-exponent">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/truncated-square-shell/paper.pdf"><img src="solves/truncated-square-shell/preview.png" alt="First page of A Lean replication of Huang’s 37-cell shell" width="480"></a>
<p><strong><a href="solves/truncated-square-shell/paper.pdf">A Lean replication of Huang’s 37-cell shell</a></strong><br>
<a href="solves/truncated-square-shell/Shell.lean">Lean sources</a> · <a href="solves/truncated-square-shell/README.md">Scope and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.lean-huang-37-cell-shell">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/riffle-rank-lower-bound/paper.pdf"><img src="solves/riffle-rank-lower-bound/preview.png" alt="First page of An all-field lower bound for two-block riffle rank on 32 symbols" width="480"></a>
<p><strong><a href="solves/riffle-rank-lower-bound/paper.pdf">An all-field lower bound for two-block riffle rank on 32 symbols</a></strong><br>
<a href="solves/riffle-rank-lower-bound/upstream/">Lean sources</a> · <a href="solves/riffle-rank-lower-bound/README.md">Scope and verification</a> · <a href="https://www.alphaxiv.org/abs/2612.two-block-riffle-rank-lower-bound">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partition-valuations/paper.pdf"><img src="solves/colored-partition-valuations/preview.png" alt="First page of Odd parts of binary partitions and valuations of four-ary partitions" width="480"></a>
<p><strong><a href="solves/colored-partition-valuations/paper.pdf">Odd parts of binary partitions and valuations of four-ary partitions</a></strong><br>
<a href="https://hexagonmath.org/2612.00392v1">Hexagon preprint</a> · <a href="solves/colored-partition-valuations/proof/Solution.lean">Lean</a> · <a href="solves/colored-partition-valuations/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.binary-partitions-four-ary-valuations">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/exact-dilation-valuations/paper.pdf"><img src="solves/exact-dilation-valuations/preview.png" alt="First page of Exact dilation valuations for colored binary partitions" width="480"></a>
<p><strong><a href="solves/exact-dilation-valuations/paper.pdf">Exact dilation valuations for colored binary partitions</a></strong><br>
<a href="https://sarveshkapre.com/papers/exact-dilation-valuations/">Submitted to Monatshefte für Mathematik</a> · <a href="solves/exact-dilation-valuations/proof/Solution.lean">Lean</a> · <a href="https://hexagonmath.org/2612.00355v1">Hexagon preprint</a> · <a href="solves/exact-dilation-valuations/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.dilation-valuations-colored-binary-partitions">alphaXiv AI Track</a> · <a href="https://mathworld.wolfram.com/ColoredBase-PowerPartition.html">MathWorld citation</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/initial-permutable-words/paper.pdf"><img src="solves/initial-permutable-words/preview.png" alt="First page of Parity and successive ratios of initial-permutable binary words" width="480"></a>
<p><strong><a href="solves/initial-permutable-words/paper.pdf">Parity and successive ratios of initial-permutable binary words</a></strong><br>
<a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000003&amp;version=1">Palomar</a> · <a href="solves/initial-permutable-words/proof/Solution.lean">Lean</a> · <a href="solves/initial-permutable-words/reading-2026-12-26.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.initial-permutable-binary-words">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/eight-positive-roots/paper.pdf"><img src="solves/eight-positive-roots/preview.png" alt="First page of Eight positive roots for a shifted product of two trinomials" width="480"></a>
<p><strong><a href="solves/eight-positive-roots/paper.pdf">Eight positive roots for a shifted product of two trinomials</a></strong><br>
<a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000034&amp;version=1">Palomar</a> · <a href="solves/eight-positive-roots/proof/Solution.lean">Lean</a> · <a href="solves/eight-positive-roots/reading-2026-12-26.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.shifted-trinomial-product-positive-roots">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/trihexagonal-shell/paper.pdf"><img src="solves/trihexagonal-shell/preview.png" alt="First page of Connected shells in the trihexagonal tiling" width="480"></a>
<p><strong><a href="solves/trihexagonal-shell/paper.pdf">Connected shells in the trihexagonal tiling</a></strong><br>
<a href="solves/trihexagonal-shell/enclosure.svg">Construction</a> · <a href="solves/trihexagonal-shell/Shell.lean">Lean witness</a> · <a href="solves/trihexagonal-shell/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.connected-shells-trihexagonal-tiling">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/csirmaz-duality/paper.pdf"><img src="solves/csirmaz-duality/preview.png" alt="First page of Duality can increase the complexity of perfect secret sharing" width="480"></a>
<p><strong><a href="solves/csirmaz-duality/paper.pdf">Duality can increase the complexity of perfect secret sharing</a></strong><br>
<a href="solves/csirmaz-duality/README.md">Preprint and verification</a> · <a href="solves/csirmaz-duality/formal/src/">Lean</a> · <a href="https://www.alphaxiv.org/abs/2612.duality-perfect-secret-sharing-complexity">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/factorization-poset-sign/paper.pdf"><img src="solves/factorization-poset-sign/preview.png" alt="First page of A Möbius-sign counterexample in a factorization poset" width="480"></a>
<p><strong><a href="solves/factorization-poset-sign/paper.pdf">A Möbius-sign counterexample in a factorization poset</a></strong><br>
<a href="solves/factorization-poset-sign/MobiusResult.lean">Lean certificate</a> · <a href="solves/factorization-poset-sign/verification.txt">Verification</a> · <a href="solves/factorization-poset-sign/reading-2026-12-21.pdf">Reading edition</a> · <a href="https://www.alphaxiv.org/abs/2612.mobius-sign-factorization-poset-counterexample">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/iterated-duchon-transform/paper.pdf"><img src="solves/iterated-duchon-transform/preview.png" alt="First page of A counterexample to iterated Duchon supercongruences" width="480"></a>
<p><strong><a href="solves/iterated-duchon-transform/paper.pdf">A counterexample to iterated Duchon supercongruences</a></strong><br>
<a href="solves/iterated-duchon-transform/DuchonIteration.lean">Lean proof</a> · <a href="solves/iterated-duchon-transform/verify.py">Exact calculation</a> · <a href="https://www.alphaxiv.org/abs/2612.iterated-duchon-supercongruences-counterexample">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/reversed-fractions/paper.pdf"><img src="solves/reversed-fractions/preview.png" alt="First page of Logarithmic growth of Havermann and Hanna’s reversed continued fractions" width="480"></a>
<p><strong><a href="solves/reversed-fractions/paper.pdf">Logarithmic growth of Havermann and Hanna’s reversed continued fractions</a></strong><br>
<a href="solves/reversed-fractions/Greedy.lean">Greedy construction</a> · <a href="solves/reversed-fractions/Growth.lean">Growth proof</a> · <a href="https://www.alphaxiv.org/abs/2612.reversed-continued-fractions-logarithmic-growth">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/convolution-ratio-limits/paper.pdf"><img src="solves/convolution-ratio-limits/preview.png" alt="First page of Ratio limits for the convolution inverses of the nonprimes and Thue–Morse sequence" width="480"></a>
<p><strong><a href="solves/convolution-ratio-limits/paper.pdf">Ratio limits for the convolution inverses of the nonprimes and Thue–Morse sequence</a></strong><br>
<a href="solves/convolution-ratio-limits/A225127.lean">Nonprime proof</a> · <a href="solves/convolution-ratio-limits/A225132.lean">Thue–Morse proof</a> · <a href="https://www.alphaxiv.org/abs/2612.convolution-inverses-ratio-limits">alphaXiv AI Track</a></p>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/parallel-repetition/paper.pdf"><img src="solves/parallel-repetition/preview.png" alt="First page of Exact thresholds for round-by-round soundness under parallel repetition" width="480"></a>
<p><strong><a href="solves/parallel-repetition/paper.pdf">Exact thresholds for round-by-round soundness under parallel repetition</a></strong><br>
<a href="solves/parallel-repetition/GeneralUpperBound.lean">Lean theorem</a> · <a href="https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294">Submission</a> · <a href="https://www.alphaxiv.org/abs/2612.round-by-round-soundness-parallel-repetition">alphaXiv AI Track</a></p>
</td>
<td width="50%" valign="top">
<a href="solves/pequalnp-batch-proofs/paper.pdf"><img src="solves/pequalnp-batch-proofs/preview.png" alt="First page of Replaying three finite Lean proofs from the PEqualNP archive" width="480"></a>
<p><strong><a href="solves/pequalnp-batch-proofs/paper.pdf">Replaying three finite Lean proofs from the PEqualNP archive</a></strong><br>
<a href="solves/pequalnp-batch-proofs/README.md">Archived submissions</a> · <a href="solves/pequalnp-batch-proofs/replay.txt">Independent replay</a> · <a href="https://www.alphaxiv.org/abs/2612.lean-proofs-pequalnp-archive">alphaXiv AI Track</a></p>
</td>
</tr>
</table>

### Published journal article

<a href="https://doi.org/10.5281/zenodo.22922"><img src="catalog/paper-previews/sensor-security-2014.png" alt="Title and authors on the first page of Advanced Security Guard with PIR Sensor for Commercial and Residential Use" width="380"></a>

**Advanced Security Guard with PIR Sensor for Commercial and Residential Use** (2014). Sarvesh Kapre, Saurabh Salunkhe, Rohan Thakkar, Akshay Pawar and Omkar Malusare. [Journal PDF](https://fs.unm.edu/AdvancedSecurityGuard.pdf) · [Archival DOI](https://doi.org/10.5281/zenodo.22922) · [Thumbnail license (cropped)](https://creativecommons.org/licenses/by/4.0/)

---

[Research report](https://sarveshkapre.com/research-report.html) · [Complete catalog](catalog/) · [Discoveries ledger](https://sarveshkapre.com/discoveries/) · [Lean index](catalog/lean.md) · [Verification guide](CONTRIBUTING.md)
