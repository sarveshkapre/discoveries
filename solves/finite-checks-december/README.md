# Finite computations in combinatorics and number theory

Sarvesh Kapre · December 19, 2026

The checks below use exact arithmetic. Each count describes the stated finite range. The results neither establish priority nor certify a general theorem beyond that range. Codex assisted with the calculations, replay and exposition.

## Reproduction

Run `python3 -IB check.py` with Python 3.11 or newer and compare its output with [the recorded totals](results.json). Run `python3 -IB slopes.py` for the additional signed-coefficient tests. Keep assertions enabled. Both scripts use only the standard library.

### Coefficients at three

Let A(n) be the coefficient of x^(cn) in (1+x)^(an)(1−x)^(bn), using formal series for negative exponents. The test at c=1 checks A(3u)−A(u) modulo 27 for u=1,2. Over −4 ≤ a,b ≤ 4 both vanish precisely for pairs congruent to (0,0), (0,1), (1,0) or (2,2) modulo three. The [checker](check.py) compares the defect at three successive levels for c=1,2,3,4 and u=1,2,4,5. At (a,b,c)=(5,3,4) the first nonzero test among positive u coprime to three occurs at 16.

[Prior coefficient calculation](https://github.com/rbajaj5/a183068-supercongruence/blob/890c00dcb97883aff6f938cc80cb61efaf125566/related-results/A263843ReversionCoefficientReduction.md) · [Existing solution of Bala’s named question](https://github.com/lefttosolve2/open-math-agents/blob/c4fdeb32684f9319d290ba5ad1c37abbd9051758/proofs/oeis-a370097.lean)

### Paired factorials

For odd n=2k+1 the tested expression is a(n)=(−1)^(k+1) 2(3k+1)! / (n (k!)³), with even terms zero. For n=3,9,…,1497 the valuation at three of a(n)−a(n/3) equals the valuation of a(n/3) plus 3v₃(n)−1. The sum check covers indices 1 through 104. [Bala’s question](https://oeis.org/A364514) concerns primes at least five.

### Binary digits of powers

For odd bases 3 through 65, bit positions n=1 through 10 (units at zero) and offsets 0,1,3,8, the code computes 2^n consecutive digits and their binomial transform modulo two. In 1,092 nonzero rows the multiplicity at one is 2^n−L−1 with L=2^max(0,n−t), where t is the larger of the valuations at two of the base minus one and the base plus one. The other 188 rows are zero. See the [full](https://oeis.org/A037096) and [half](https://oeis.org/A037097) base-three rows and the work of Karttunen and Gu.

### Powers of geometric polynomials

Write a(n,j) for the coefficient of x^j in (1+x+…+x^(d−1))^n. Take d=2 through 10, n=1 through 83 and p in {3,5,7,11,13} dividing n but not d. Put q=p^vₚ(n). When p divides j, a(n,j) agrees with a(n/p,j/p) modulo q². Otherwise q divides the coefficient. The sums of powers of the entire rows agree modulo q² for powers two through eight. The code builds the rows by repeated convolution. Prior work on [Bala’s trinomial case](https://oeis.org/A132303) includes [the logarithmic argument](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A132303TrinomialCubeTower.md) and [all powers for trinomials](https://github.com/dwilfand-sys/open-math-agents/tree/02b244af964672dc6b8dbe60ce6d4a9ffa4c284f/research/a132305-trinomial-power-sums).

### A construction in one truncated ring

In characteristic two, take the span of 1, t, t³, t⁷ and t¹⁵ modulo t²⁷. Extract the degree-26 coefficient of a product of five vectors. The only basis multiset contributing to that coefficient uses each monomial once. Thus the form is nonzero and alternating, since terms with two equal inputs cancel in pairs. The code also counts the distinct values 2a+b below each cutoff for 231 and 295 candidate valuation tuples respectively. These tests alone give no lower bound for arbitrary subspaces or products of rings. Compare [the cyclic problem](https://hexagonmath.org/2612.01482v1).

### Cyclic sumsets and representation graphs

In odd cyclic groups of orders 3 through 31 the search considers subsets A of sizes two through five, up to translation. Require the sum of the set to have exactly one representation as a multiset of the same size from A. For 17 of the 2,268 qualifying classes, the size of 2A+A (first term dilated by two) equals |A|(|A|+1)/2. In this range equality coincides with the orbit test in the code. For each residue r, join distinct b,c in A when 2a+b+c=r for some a in A. The 34,544 nonempty graphs have cycle rank at most one, and rank zero when r/2 belongs to A+A. See [Genkin](https://arxiv.org/abs/2612.19109) and [Renneson](https://hexagonmath.org/2612.01482v1) for related results.

## Small projective planes

In [pjscruggs’s circuit model](https://github.com/open-goat/pequalnp-proofs/discussions/19729), true incidences earn one point and false positives lose one. The [prior argument](https://github.com/sarveshkapre/pequalnp-proofs/tree/b78e2d07f907783d707957b1d592d8b4d40d4a08/notes/star-intersection-atlas/three-gate-plane-approximation) supplies the pencil construction and the unrestricted large-order theorem. The following computations test parts of a proposed small-order extension. The passage from arbitrary circuits to the finite tables remains a separate mathematical argument.

Run these commands from [planes](planes/) with Python 3.11+, Clang supporting C++20 and, for the final row, Lean 4.36.0. Use a writable temporary directory.

| Command | Scope of the replay |
| --- | --- |
| `python3 -IB sources/small-orders/fano.py` | [All 49 cells](planes/fano.txt) give 18 hits, no false positives and three misses. |
| `python3 -IB check.py` | [Order seven](planes/seven.txt) gives 68 hits and no false positives. Two enumerations agreed on 184,561 residual records. The retained checker resolved every record. |
| `python3 -IB check_other_orders.py order-eight` | [Order eight](planes/eight.txt) reproduces the table digest with 22,468 residual cases. |
| `python3 -IB check_other_orders.py bounded` | [Bounded errors](planes/bounded.txt) reproduces both tables byte for byte. Explicit examples score 28, 38 and 48 at orders three through five. The unrestricted order-five optimum remains open here. |
| `python3 -IB check_lemmas.py /path/to/lean-4.36.0` | [Kernel replay](planes/lean.txt) checks the supporting star-clearing, marked-type and error-endpoint lemmas. |

The current order-seven upper-bound checker differs from the earlier recorded revision. The replay above uses the included source with SHA-256 `682786360226ee98ede968b4f2c91acf68cbeacbdbc1443b2e9e83fb7c3658c5` and the matching historical inventory. The three Lean modules cover supporting lemmas only.
