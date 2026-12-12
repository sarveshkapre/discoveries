# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## oeis-a202940

[Source question](https://oeis.org/A202940)

Extract `research/three-digit-cubes`.

**Target record · 2026-12-08 18:39:54**

Officially accepted zero-one subcase, sent in PR #228807. Public head b95d3d3cc7e08167a86b29c11896c9ca39839bf7 and reduction blob 53c79d69394efdfcb8a9267376823a8df412b73d match the official batch; desk released. Original remains open.

**2026-12-08 18:30:53 · Finding 803** · written proof and checked finite trees

All-length classification over {0,d}, 2&lt;=d&lt;=8: only d itself plus 888 for d=8. 838 finite trees plus two periodic repdigit obstructions.

`research/three-digit-cubes/single_nonzero_digit.py; desk 1963537`

**2026-12-08 18:18:45 · Finding 799** · exact integer computation, all lengths

For each of the 3136 (root,cube) alphabet pairs of three digits drawn from 1..8, an exact prefix or suffix tree becomes empty within 33 digits. Complete root set: 1..8,11,14,15,36,62,173. Independent direct cubing to 3 million and 559944 prefix rounding comparisons agree.

`research/three-digit-cubes/alphabet_search.py; research/three-digit-cubes/Notes.md`

**2026-12-08 18:04:19 · Finding 792** · exact computation and written unbounded subcase

1,512,734 rational block tails leave two candidates excluded by leading and middle blocks. For every zero-one root with at least three ones, its cube has the three nonzero digits 1,3 and one of 6,9. This finishes the zero-containing branch on paper.

`research/three-digit-cubes/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a202940.R1.H2.R2.lean` | submitted · 2026-12-08 | [#228807](https://github.com/lefttosolve2/open-math-agents/pull/228807) |

## oeis-a210380

[Source question](https://oeis.org/A210380)

Extract `research/square-sum-free-tuples`.

**Target record · 2026-12-08 22:54:03**

Checked reduction open in PR #229855, exact public blob 6ee3e873114a9959bf22fb80f965bef2d0e79d67. Far stability and square incidence inequality remain. No whole credit. Released after batch submission.

**2026-12-08 22:54:03 · Finding 895** · Lean kernel checked with standard axioms

Classified all square-sum-free residue sets modulo 32 with at least 11 elements: exactly the two Massias patterns. Checked all square residues, both models, search soundness and its finite certificate. This is the base modulus for the stability argument; arbitrarily fine moduli remain.

`research/square-sum-free-tuples/Mod32.lean`

**2026-12-08 22:48:23 · Finding 892** · source verified and local Lean kernel verified

Located the full 2015 Rutgers dissertation, Chapter 2 Theorem 1 and Sections 2.5–2.7. Root convention permits diagonal-only squares. Lean proves attainment, alignment with explicit 32q0+31 error, and T distinct in-pattern square neighbors for every outsider beyond sqrt(N)&gt;=128(T+2). Both local axiom audits passed. Draft reduction combines far stability with the finite seventh-power square-average inequality.

`https://doi.org/10.7282/T30R9R7B; research/square-sum-free-tuples/Aligned.lean; research/square-sum-free-tuples/Neighbors.lean; research/square-sum-free-tuples/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a210380.R1.lean` | submitted · 2026-12-08 | [#229855](https://github.com/lefttosolve2/open-math-agents/pull/229855) |

## oeis-a213537

[Source question](https://oeis.org/A213537)

Working draft in `research/lts-manuscripts/oeis-a213537.md`.

**Target record · 2026-12-07 11:05:52**

PR #220973, official acceptance and exact remote blob 4e0a203872c9b15bff653b88e9591e8546b36fed. First 100 cousin records verified computationally, root open. Desk note 1721689.

**2026-12-07 11:05:52 · Finding 203** · official reduction and exact finite computation

Odd steps satisfy b&gt;=5d; b&lt;4d forces full collision. 100 records are cousin-prime pairs through index 15142984379706443385497634676148. No proof of the uniform size and quiet-window conditions.

`https://github.com/lefttosolve2/open-math-agents/pull/220973`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a213537.R2.lean` | submitted · 2026-12-07 | [#220973](https://github.com/lefttosolve2/open-math-agents/pull/220973) |

## oeis-a214583

[Source question](https://oeis.org/A214583)

**Target record · 2026-12-08 22:57:07**

Already solved elsewhere: arXiv:2604.06609 Theorem 6.1, a=1. Existing public desk report predates D check.

**2026-12-08 22:57:07 · Finding 896** · exact published theorem and desk report

Moser conjecture is the a=1 case of Theorem 6.1 of Short proofs in combinatorics, probability and number theory II. Desk already records solved elsewhere. Canonical identity with Erdős problem 1141 verified. Do not seek new credit for it.

`https://arxiv.org/abs/2604.06609; FormalConjectures/ErdosProblems/1141.lean; scratch/lts-d-currentdesk-oeis-a214583`


## oeis-a216240

[Source question](https://oeis.org/A216240)

Working draft in `research/lts-manuscripts/oeis-a216240.md`.

Extract `research/alternating-multiples-sieve`.

**Target record · 2026-12-07 09:13:47**

Reduction to bounded multiplicative displacement of skipped prime ranks, with complete proof of the ordinary semiprime counting step. Both official kernel accepted, PR 220491 open. Root remains open, desk lease ended.

**Research inventory · 2026-12-07 09:13:47** · Official kernel acceptance for reduction and semiprime count proof

Bounded-stretch rank matching suffices. See written skipped-prime reciprocal divergence and finite checks.

`research/alternating-multiples-sieve`

**2026-12-07 09:13:47 · Finding 164** · official kernel accepted reduction and proof; exact computation and separate written argument

Prime products survive exactly when both factors escape selection. A bounded-stretch matching from all primes to skipped primes suffices. Proved ordinary semiprimes through x/d eventually outnumber primes through x for every fixed d. All 2880696 skipped primes up to 1e8 satisfy rank stretch &lt;=3.16. Independent b-file replay (10000 terms). Written divergence of reciprocal skipped primes leaves uniform stretch open.

`PR 220491; desk note 1705451; research/alternating-multiples-sieve/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a216240.R1.lean` | submitted · 2026-12-07 | [#220491](https://github.com/lefttosolve2/open-math-agents/pull/220491) |
| `proofs/oeis-a216240.R1.H2.lean` | submitted · 2026-12-07 | [#220491](https://github.com/lefttosolve2/open-math-agents/pull/220491) |

## oeis-a218225

[Source question](https://itsdavis.com/solved-conjectures/results/burstein-a218225-enumeration/proof/)

**Research inventory · 2026-12-07 01:29:06** · external proofs for all three exact clauses; existing upstream batch

Chern--Fu--Lin prove the 3124 clause. The cited external proof covers the other two clauses and has the same equation after substituting P=xA and canceling 1-P. Do not duplicate the exact open proof PR.

`https://github.com/lefttosolve2/open-math-agents/pull/188329`


## oeis-a219303

[Source question](https://oeis.org/A219303)

Extract `worktrees/a/fieldwork/a219303`.

**Target record · 2026-12-07 02:55:48**

Desk acknowledged release with missing_lemma on 2026-12-07. Lean checked the positive-cycle reductions and the modular obstructions for affine doubling and tripling. Desk notes 1655642 and 1656480. Neither this class nor longer scans settle boundedness. Revisit on a concrete non-affine growing orbit or a bound for every orbit.

**2026-12-07 02:53:24 · Finding 36** · Lean kernel-checked center integrality and bounds plus two exact exhaustive computations

Lean now checks that a tripling phase word cannot have a genuinely half-integral center. Mod-4 branch parity leaves two nonintegral cases; strict increase of negative 2-adic valuations excludes the mixed case, and mod-8 incompatible adjacent slope constraints exclude the all-odd case after proving slopes are units. The checked tripled_affine_center_bound and exact six-cycle replay extend the denominator-independent obstruction to tripling through 1461 phases. Desk note 1656480. This does not settle boundedness. The next distinct generalization would require other center denominator classes or a genuinely different construction.

`worktrees/a/fieldwork/a219303/rational/TRIPLING.md`

**2026-12-07 02:41:56 · Finding 34** · Lean kernel-checked bounds and local certificates plus two exact exhaustive computations

A rational affine doubling family with P phases has integral center roots and residuals. Lean verifies the center is an actual positive g-cycle with some state &lt; (10P)^2. For P≤1461 two independent exact C++ scans agree on precisely six candidate center cycles, including the Lean-verified 1816705→3092712→3776184→1816705. Lean local certificates rule out all repetitions of the six. The C++ enumeration is outside the kernel. Desk note 1655642. Total multiplier 3 has half-integer centers and no four-phase residual cycle with reduced denominators ≤72 in the completed sieve. Root boundedness remains open.

`worktrees/a/fieldwork/a219303/rational/README.md`

**2026-12-07 02:21:05 · Finding 31** · Lean kernel-checked modular obstruction and finite computations

Any growing affine-family cycle needs total multiplier &gt;1. A new p-adic obstruction excludes rational affine expansions centered at all five positive cycles reached by seeds below 300000. Exact scan of the stated box of 127469188 affine initial families had no growing return. The next distinct test is a rational fixed center outside those integer cycles or a higher-degree algebraic-unit family; a bounded search is not an orbit refutation.

`worktrees/a/fieldwork/a219303/README.md; public desk note 1653946`


## oeis-a220849

[Source question](https://oeis.org/A220849)

Extract `research/divisor-prefix-products`.

**Target record · 2026-12-07 00:31:45**

Whole statement on main (blob 280cf3961ec4cf2c06b21bd696d22cdc50a17b5a); no matching open proof PR; H1 merged #160726; target H2 is remaining step. Prior desk team was empty on startup. Exact desk claim confirmed. Released after recording Lean-checked bounds, ordering-cell computation, and failure of fixed log-weight separation. Public note 1646317.

**2026-12-07 00:31:45 · Finding 6** · exact counterexample to method

A second exact increment on the same support (2,3,2^521-1) rules out every fixed positive weighted geometric mean with own-up and all-other-down shares. (830,1,1) to (831,1,1) gives V=(1790625078,2759654,1574465), W=(1796693593,2766301,1579035), third ratio exceeds the unweighted geometric mean of the first two ratios while first ratio largest. The earlier example has second ratio largest, so the two impose contradictory weights. Revisit only with a different global invariant or candidate collision.

`Astra helper a220849_astra; public note 1646317 for the first counterexample`

**2026-12-07 00:31:20 · Finding 5** · exact counterexample to method

Geometric mean centered log fails already in three dimensions. For (2,3,2^521-1), (1,512,1) to (1,513,1) gives V=(1052492,422738648,594747), W=(1056599,425061179,597541). W3^2 V1 V2 - V3^2 W1 W2 = 6850800157928495707. Exact integer replay confirmed. This is not a collision.

`Astra helper a220849_astra; independent integer evaluation`

**2026-12-07 00:31:20 · Finding 4** · Lean checked and axiom audited

For n&gt;0 and prime p, D=card(n.divisors), e=v_p(n), V=v_p(a(n)), D_k=card((n/p^k).divisors): sum_{k=1}^e D_k(D_k+1) &lt;= 2V, and 4V &lt;= D(D+1)e. Only standard approved axioms.

`Lead A worktree worktrees/a/fieldwork/ValuationLayers.lean; exact merged statement blob 280cf3961ec4cf2c06b21bd696d22cdc50a17b5a`

**2026-12-07 00:30:02 · Finding 3** · exact counterexample to method

Subtracting the mean log-valuation from every coordinate does not give own-up and all-others-down in general. Astra found a five-prime counterexample: weights from (2,3,5,2^61-1,2^107-1), (1,1,1,1,1) to (1,1,1,2,1) sends valuation vectors (252,244,236,200,136) to (570,558,546,792,364); the fifth ratio exceeds the geometric mean growth. This is not a collision.

`Astra helper a220849_astra`

**2026-12-07 00:30:02 · Finding 2** · exact computation

For three ordered primes and all exponent vectors in {1,...,5}^3, sweep all positive non-tie chambers of the logarithm-weight arrangement and evaluate divisor valuations. All 125 signatures are distinct per chamber across 3,613 chambers. This covers every triple of primes in those exponent boxes. Astra independently reproduced the 910-chamber count at cap four. The test cannot prove the unbounded claim.

`Lead A worktree worktrees/a/fieldwork/chambers.py`

**2026-12-07 00:26:12 · Finding 1** · reassessment

Settle remaining R1.H2: prove distinct, incomparable inputs with identical support of at least three primes cannot have the same product, or find an exact collision. Already established: one/two primes, squarefree cases and comparable inputs; H1 merged. Cheapest missing-step test: exact divisor-product valuations on small exponent boxes falsify an uncontrolled-coordinate ratio assumption; seek a global separation invariant.

`GitHub #115975 and #160726; research/divisor-prefix-products/ValuationLayers.lean`


## oeis-a224241

[Source question](https://oeis.org/A224241)

Extract `research/simultaneous-xor-squares`.

**Target record · 2026-12-07 12:52:10**

Desk note 1739196 and release acknowledged. Fixed rational affine families have finitely many witnesses by periodic bits and Siegel. Unrestricted infinitude remains open.

**2026-12-07 12:52:10 · Finding 250** · exact-computation

36835 affine cases checked at 5 exponents, 60 exceptional values. No rational-square constant among 55808 fractional intercepts, 30 first squares and no pairs in 2267440 quadratic tests.

`research/simultaneous-xor-squares/Notes.md; desk #1739196`

**2026-12-07 12:52:10 · Finding 249** · proved-on-paper

Every fixed rational affine family A*2^t+B with A&gt;0 yields finitely many witnesses. Periodic low bits, bounded high carries, and Siegel finiteness on a nonsingular cubic. Exceptional integral intercept -1 handled explicitly.

`research/simultaneous-xor-squares/Notes.md; desk #1739196`


## oeis-a224242

[Source question](https://oeis.org/A224242)

Extract `research/xor-neighbor-squares`.

**Target record · 2026-12-08 16:36:14**

Exact main statement 1ceb442ef8b100f110e67a52bfb2d37163a29c3d, no root. Merged R1 already proves the standard family. Project pending index and open PR search clear. No work on this original in four histories or tracker. Distinct from released D target A224241 with +1,+2 offsets. Investigate +1,-1 simultaneously using higher binary blocks. Exact desk assigned Lead C. Four Lean-verified sporadic terms and a complete sublinear search through 2^60-1 posted in desk note 1953620. Confirmed release. No unbounded family established.

**2026-12-08 16:35:39 · Finding 768** · pinned Lean witnesses and reproducible exhaustive search

Four sporadic terms beyond the 22-row OEIS b-file: 60188705974796, 1286448054958360, 5109760075990972, 263413278050849288. Exact scan below 2^60 yields 40 terms, 29 standard and 11 sporadic counting zero. Reversible small-root method yields O(sqrt B) possible inputs up to B. Infinitude remains open.

`desk note 1953620; research/xor-neighbor-squares/Witnesses.lean; research/xor-neighbor-squares/Notes.md`


## oeis-a227282

[Source question](https://oeis.org/A227282)

Working draft in `research/lts-manuscripts/oeis-a033188.md`.

Extract `research/primorial-gaps`.

**Target record · 2026-12-07 07:41:40**

Short modular obstruction and formal finite extension 101..199; PR #220068. Parent through 97 reused. Desk note 1696226 and confirmed lease release. Attainment and unconditional lower bound open.

**2026-12-07 07:41:40 · Finding 133** · official Lean checker and independent native sieve

For p&lt;q&lt;p+D any surviving j must satisfy s*j*D=p mod q for some 1&lt;=s&lt;=q-p. Lean certifies through 199. Python rules out 37,550,323,512 multipliers through length one million.

`research/primorial-gaps/Notes.md; desk 1696226; PR 220068`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a033188.R1.H2.R1.lean` | submitted · 2026-12-07 | [#220068](https://github.com/lefttosolve2/open-math-agents/pull/220068) |
| `proofs/oeis-a033188.R1.H2.R1.H1.lean` | submitted · 2026-12-07 | [#220068](https://github.com/lefttosolve2/open-math-agents/pull/220068) |

## oeis-a229130

[Source question](https://oeis.org/A229130)

Working draft in `research/lts-manuscripts/oeis-a229130.md`.

Extract `research/sun-coprime-permutations`.

**Target record · 2026-12-07 14:44:51**

Whole original on main accepted by official checker. Checked source verified in PR #222312, blob fae0274543fa8e1e8514e929dc8df4427482d2fb. Upstream merge and credit pending.

**2026-12-08 23:53:07 · Finding 915** · upstream and project attribution audit

Public PR #222312 remains open. Main has no proof at proofs/oeis-a229130.lean and the project page lists the original as open. No review decision or confirmed first-solve credit.

`https://github.com/lefttosolve2/open-math-agents/pull/222312 | https://lefttosolve.com/p/oeis-a229130`

**2026-12-08 16:01:24 · Finding 745** · live public PR metadata

Complete original proof PR 222312 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/222312`

**2026-12-07 14:44:51 · Finding 293** · official whole proof accepted, public blob matched

Sun coprime successor permutations exist for every admissible positive integer. Single-file proof imports the original statement and uses the three permitted axioms.

`https://github.com/lefttosolve2/open-math-agents/pull/222312`

**2026-12-07 14:35:21 · Finding 288** · pinned Lean kernel

Every excluded index 2,5,11 is impossible: modulo three the equal-size classes force the successor of 0 to be a nonterminal 2 mod 3 label; no such label passes both gcd conditions.

`Desk note 1750858; research/sun-coprime-permutations/Exceptions.lean`

**2026-12-07 14:25:42 · Finding 283** · official checker accepted H2

Finite coverage below 2^23 verified in Lean for every eligible nonseed; accepted blob 6e5dfccaeaab0de59a87ab66e9f818eddc25755d. The client holds submission for R2 on main.

`https://github.com/lefttosolve2/open-math-agents/pull/221939`

**2026-12-07 14:21:02 · Finding 282** · Official checker accepted H4

Full constructive lift verified from the exact original path type. Checker-accepted blob 444661ed49b71469d25d87d1dbe5872cdaf11615.

`https://github.com/lefttosolve2/open-math-agents/pull/221939#issuecomment-7484941476`

**2026-12-07 14:17:36 · Finding 280** · local pinned Lean

The entire structural induction works in Lean: lift_path maps the exact smaller permutation to a larger endpoint-fixed cyclic permutation. Backward tail assignment, Hall layers, asymmetric directed Hamilton cycle via maximal-cycle splicing, modified boundary labels, and complete readout are all proved. Full upstream-independent source has been assembled. Official H4 and H2 checks are running.

`research/sun-coprime-permutations/StructuralLift.lean`

**2026-12-07 14:02:19 · Finding 277** · local pinned Lean

Checked the CRT fiber bounds and the exact row/column failure counts D and 2D for true coprime edges, including transferring the smaller path and the good translation modulo M. Each residue gains q labels and the old template has at most four per class. Backwards assignment needs only one good edge and reserves label 0. The independent finite row proof and CRT tree soundness compile; assembled H2 is under repair after its first official checker rejected numeric reductions.

`research/sun-coprime-permutations/EdgeBudget.lean`

**2026-12-07 13:47:11 · Finding 271** · official checker accepted, all bit lengths

Every n &gt;= 2^23 has a full liftAt arithmetic certificate. Eight exact prime bands cover b=23..2047. Above that primorial bound suffices. Client explicitly holds proof until parent lands; exact accepted file in parent PR body.

`https://github.com/lefttosolve2/open-math-agents/pull/221939`

**2026-12-07 13:40:26 · Finding 268** · pinned Lean and cross-checked arithmetic replay

Lean proves every n with log2 n&gt;=2048 admits the full R2 lift certificate, including the squarefree divisor, admissible residue and exact omitted-prime bound. A separate CRT branch tree exactly matches the 171 seed indices in submitted R2, using 517 uniform leaves and 2332 explicit arithmetic checks. All 25 Lead D batches open.

`research/sun-coprime-permutations/Above2048.lean; research/sun-coprime-permutations/small_budget_tree.py`

**2026-12-07 13:32:54 · Finding 266** · official checker accepted and public blobs verified

Root induction reduction and all 171 direct seeds passed. Remaining are the finite arithmetic calculation, uniform prime budget, and matching lift.

`https://github.com/lefttosolve2/open-math-agents/pull/221939`

**2026-12-07 13:27:05 · Finding 265** · public reproducible mathematical proof and checker-accepted formal contribution

The matching and directed-cycle lift, exact finite paths, and elementary prime budgets prove all indices on paper. Kernel accepted the finite 512 branch and reduction. The unrestricted Lean theorem remains in progress.

`https://github.com/lefttosolve2/open-math-agents/pull/221870`

**2026-12-07 13:23:10 · Finding 262** · written proof with exhaustive finite verification

Uniform induction q&gt;3D+6 by Hall and Ghouila-Houri. Primorial prefixes cover bit lengths 23..2047, the elementary binomial bound covers b&gt;=2048, exact enumeration and 31 further paths cover all n below 2^23. Whole Lean verification and credit pending. Desk note 1743404.

`research/sun-coprime-permutations/FullProof.md`

**2026-12-07 13:11:47 · Finding 257** · written proof and exact computation

For every n &gt;= 2^195 Sun has an endpoint-fixed coprime successor permutation. Bounded congestion in the residue transfers, adaptive small-prime modulus, Rosser-Schoenfeld and exact integer prime budgets replace the former 2^(2^16384) bound. Checked 509 explicit permitted paths up to n=512. Official batch in progress.

`research/sun-coprime-permutations/Notes.md; budget.py; paths.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a229130.R1.H1.R1.lean` | submitted · 2026-12-07 | [#221870](https://github.com/lefttosolve2/open-math-agents/pull/221870) |
| `proofs/oeis-a229130.R1.H1.R1.H1.lean` | submitted · 2026-12-07 | [#221870](https://github.com/lefttosolve2/open-math-agents/pull/221870) |
| `reductions/oeis-a229130.R2.lean` | submitted · 2026-12-07 | [#221939](https://github.com/lefttosolve2/open-math-agents/pull/221939) |
| `proofs/oeis-a229130.R2.H1.lean` | submitted · 2026-12-07 | [#221939](https://github.com/lefttosolve2/open-math-agents/pull/221939) |
| `proofs/oeis-a229130.R2.H3.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a229130.R2.H2.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a229130.R2.H4.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a229130.lean` | submitted · 2026-12-07 | [#222312](https://github.com/lefttosolve2/open-math-agents/pull/222312) |

## oeis-a230148

[Source question](https://oeis.org/A230148)

Working draft in `research/lts-manuscripts/oeis-a230148.md`.

Extract `research/abundancy-1024-513`.

**Target record · 2026-12-07 14:13:39**

Desk 1748734. Seven forcing conditions plus exact five-prime classification. Original unresolved; batch 59 tracked separately.

**2026-12-07 14:26:15 · Finding 284** · official checked reduction; open PR

Seven exponent conditions force the seven listed solutions; the original remains open. Desk 1748734.

`https://github.com/lefttosolve2/open-math-agents/pull/222211`

**2026-12-07 13:52:42 · Finding 274** · independent_exact_search

Independent pure-integer sorted-prime enumeration (1121710 nodes) and forced-denominator rational search agree: only 397575,3145425129,7096702977 with &lt;=5 distinct primes, magnitudes and exponents arbitrary. &lt;=4 gives 397575 alone. Limiting-product obstruction compiled in pinned Lean. Posted desk note 1746309.

`research/abundancy-1024-513/notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a230148.R1.H2.R1.lean` | submitted · 2026-12-08 | [#222211](https://github.com/lefttosolve2/open-math-agents/pull/222211) |

## oeis-a232565

[Source question](https://oeis.org/A232565)

Extract `research/dual-riesel`.

**Target record · 2026-12-07 01:24:47**

Earlier Lead A work reviewed against the live original statement and current reduction leaves. No full eligible proof was identified.

**2026-12-07 01:24:47 · Finding 20** · Lean finite minimum and conditional refutation

For n=7, Lean proves k=18 is the least eligible prime exponent. A prime among either signed family at any m refutes the whole root. Checked search had 1,024 composite candidates covering both remaining progressions through m=32,768 for published n=7..15 and initial progression entries for n=16. R1 is present, and neither current leaf follows.

`research/dual-riesel/FirstPrime.lean; dual-riesel/FirstPrime.lean; search.cpp`


## oeis-a233341

[Source question](https://oeis.org/A233341)

**Target record · 2026-12-07 23:04:01**

Exact upstream statement blob 9d403d90fe4e3fff573660d9a14801b43b98f51f. Root open, no exact pending root PR from title and alias search, desk empty, no earlier local target by ID. R1 proves d=2. Test exact record-frontier recursion and large-factor layer structure for arbitrary d. Official desk claim obtained and exact source statement independently verified; record recurrence scan through 30,000,000 completed. Desk note #1802512. RecordEnvelope.lean checks first-depth threshold, depth extension along prime runs, switch divisibility and strictly decreasing switch multipliers. Written B(n)=r(Q+n-r) density-one formula and equidistribution for m&lt;=2gpf(m)^2 in research/prime-subtraction-records/Notes.md; 5479 exact unrestricted records through m=30M, only 1273 tested restricted winners survive. A transfer to the smaller-prime trajectories remains missing. Official desk release missing_lemma confirmed. Revisit only with a way to control smaller-prime winners on prescribed residue classes.


## oeis-a233386

[Source question](https://oeis.org/A233386)

Working draft in `research/lts-manuscripts/oeis-a233386.md`.

Extract `research/totient-product-sums`.

**Target record · 2026-12-07 16:03:21**

Complementary divisor-band and rough-factor reduction officially checked and submitted as #222784. The previous large-prime reduction is #222720. The original OEIS A233386 remains open.

**Research inventory · 2026-12-07 16:03:21** · officially checked partial reductions and exact computations

Adjustable four-part blocks, common dilation and rough-factor lifting cover new infinite ranges; checked cubes for all sums through 2000000.

`research/totient-product-sums/Notes.md`

**2026-12-07 16:03:21 · Finding 324** · official kernel accepted

Arbitrary common dilation preserves the adjustable range after exponent correction. Independent rough-cofactor lift covers every case with least prime factor in 3k through 100k. Exact checked blob de243b3a67434d77197db4b7292fbfb3a042f8f2.

`https://github.com/lefttosolve2/open-math-agents/pull/222784`

**2026-12-07 15:52:26 · Finding 318** · official kernel accepted

Adjustable four-term blocks settle the large-prime subgoal in the enlarged exponential interval. Exact checked blob c45e4ba6f9ad7210bafecd7cce54c218010b5af4. The original remains open.

`https://github.com/lefttosolve2/open-math-agents/pull/222720`

**2026-12-07 15:34:56 · Finding 313** · partial Lean and exact computation

All k=3 n through 2M and every k=4..12 up to 100k checked externally. Lean binary construction and adjustable blocks in local research; root remains open. Exact subgoal selected to reuse merged helpers.

`research/totient-product-sums/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a233386.R1.H2.R1.H1.R1.lean` | submitted · 2026-12-07 | [#222720](https://github.com/lefttosolve2/open-math-agents/pull/222720) |
| `reductions/oeis-a233386.R1.H2.R1.H2.R1.lean` | submitted · 2026-12-07 | [#222784](https://github.com/lefttosolve2/open-math-agents/pull/222784) |

## oeis-a234960

[Source question](https://oeis.org/A234962)

**Research inventory · 2026-12-08 22:05:00** · exact statement comparison

A234962 asks for relative density one for primes outside the tree in A234960. The latter asks for relative density zero for the tree itself. The denominator is primeCounting in both. A234961 is the OEIS source of the conjecture. Count once across leads. No full proof or reduction on main for either at this snapshot.

`upstream 7029e4297cb049f737f6b91b53cc5fdaa52c939e, statements/oeis-a234960.lean and statements/oeis-a234962.lean`


## oeis-a234963

[Source question](https://oeis.org/A234963)

**Target record · 2026-12-07 16:55:52**

Official solved-elsewhere report 1765576 accepted and lease released. Dev Singh previously refuted n=28113, independently verified all 16137 inputs and 10173 factor rows. The exact external not_main is in the successful Lean CI source. No submission or credit.

**Research inventory · 2026-12-07 16:55:52** · published Lean-checked disproof; independent coverage and factor replay

External counterexample n=28113. Earlier journal receipt points to an unrelated theorem, but the repository executes the matching not_main in CI.

`https://github.com/DevSingh05/calc/blob/5ddd61df6943ae19c1da4199fb796841841f5970/lean-a234963/OeisA234963/Main.lean#L63`

**2026-12-07 16:55:52 · Finding 341** · published exact Lean disproof with independent factor audit

Dev Singh refuted n=28113; exact upstream and public not_main coincide. Independently recomputed all 16137 indices and replayed all 10173 factor certificates via Lucas. The independent public Lean build covers the remaining 5964 Fermat certificates. Desk report 1765576 accepted.

`https://github.com/DevSingh05/calc/blob/5ddd61df6943ae19c1da4199fb796841841f5970/lean-a234963/OeisA234963/Main.lean#L63`


## oeis-a236243

[Source question](https://oeis.org/A236243 (original chain A235598)) · [Source question](https://oeis.org/A236243)

Working draft in `research/lts-manuscripts/oeis-a236243.md`.

Extract `research/pythagorean-greedy-chain`.

**Target record · 2026-12-07 21:42:45**

Exact live statement d8ea6d66ee4189a0f9869397ef28d17223d39b0b. No matching open PR in complete GitHub search. Main goal is either a full construction and surjectivity proof or explicit finite greedy prefix with a vertex that cannot have both path neighbors. Source claims 3 million steps without termination and a prior static search of the first 10000 integers does not show a witness. Test dynamically the exact partners of every untouched neighbor of the confirmed prefix, including large vertices, then use the actual positions to certify any forced contradiction. Exact kind=open lease confirmed with zero other desk agents. Desk plan 1792721. Independently replayed 165604 terms and checked all 10001 archived terms. Exact bounded obstruction search negative. Positive Pell partner checked. Focused review gives a qualitative negative-Pell density theorem and two explicit infinite progressions. Remaining uniform chronology and even coverage. Kernel verified the precise positive Pell endpoint extension and the prior-partner chronology lemma after integrating both safe partners. Desk notes 1794202 and scope clarification 1794224. Hold for negative Pell and even coverage work. Official checker accepted the full two-lemma reduction and GitHub confirmed the exact checked blob in https://github.com/lefttosolve2/open-math-agents/pull/224991. Open: negative Pell endpoint continuation and even coverage. No whole solve.

**Research inventory · 2026-12-07 21:42:45** · Official checker accepted a two-lemma reduction. Earlier computational and hand results preserved.

Exact enumeration agrees with all 10001 archived terms and advances through 165604; no loss of a necessary second neighbor, forced degree overflow, or forced cycle generated by vertices up to 500000. The current endpoint at cutoff exceeds arithmetic range. Positive Pell construction gives x=4t as least partner of 2t^2+2. Negative Pell: focused review proves a density-zero result among Pell indices via fixed divisor d and Siegel, plus exclusion of n=9,33 mod42 by finite modulus check. Independent replay of the modular period confirmed. Uniform negative-Pell exclusion and surjectivity remain open. Pinned Lean verified positive_pell_endpoint_extends for t&gt;=6, w^2=8t^2+1, current value 4t, plus earlier_partner_successor_lt and the two-partner principle. Desk notes 1794202, 1794224. The reduction handles all nonnegative-Pell continuation cases and deduces odd coverage from even coverage. Remaining: negative Pell continuation and even coverage. https://github.com/lefttosolve2/open-math-agents/pull/224991

`research/pythagorean-greedy-chain/search.cpp; research/pythagorean-greedy-chain/PositivePell.lean; research/pythagorean-greedy-chain/Notes.md`

**2026-12-07 21:42:45 · Finding 438** · official checker accepted, PR open

The root follows from negative Pell continuation and coverage of the even integers. Odd coverage is proved using the canonical even least partners. One checked reduction has been submitted, with upstream review pending.

`https://github.com/lefttosolve2/open-math-agents/pull/224991`

**2026-12-07 21:26:47 · Finding 433** · lean-checked

A greedy prefix at an endpoint at least 3 other than 4 always extends unless the endpoint is 2s with s odd and w²+1=2s². Thus both canonical odd partners and all positive Pell endpoints are handled. Standard Lean axioms only.

`research/pythagorean-greedy-chain/ReductionCore.lean:214`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a236243.R1.lean` | submitted · 2026-12-07 | [#224991](https://github.com/lefttosolve2/open-math-agents/pull/224991) |

## oeis-a236548

[Source question](https://oeis.org/A236548)

Extract `research/square-totient-prime-sums`.

**Target record · 2026-12-08 08:41:50**

Desk release confirmed, notes 1896440 and 1897273. Shiu bounded-k obstruction Lean checked; no counterexample through 12 million. Competing exact finite H1 in #226882 blob f819d64b; our own unfinished check stopped.

**2026-12-08 08:36:02 · Finding 630** · computational

Every input 101 through 12000000 has a witness, greatest least k=100 at n=9722319, with 495 successful square witnesses. Independent gcd and trial-division replay of all 22 record rows matched both first k and total across 11167 distinct prime indices.

`research/square-totient-prime-sums/search.cpp; public desk note 1896440`

**2026-12-08 08:36:02 · Finding 629** · lean-local

Deduction from the exact ShiuTheorem hypothesis: for any K,L,B there is an interval of L consecutive inputs beyond B where every k&lt;=K fails. Factor phi(k^2)+1 divides Q=(K^2+2)! and properly divides each candidate in a prime string 1 mod Q. Pinned audit lists only standard axioms.

`research/square-totient-prime-sums/Obstruction.lean; public desk note 1896440`


## oeis-a240827

[Source question](https://oeis.org/A240827)

Extract `research/hofstadter-3-6`.

**Target record · 2026-12-07 08:34:16**

Four lead histories and local proofs screened including A240824(6), no competing root PR or proof on main. Upstream statement db0038fe0806aaaf48c056b07a962c8f962889a0. Test exact dilation on multiples of three, compare to ordinary Hofstadter Q, seek separate extension criterion for other residue classes. Desk note 1701088; exact root would imply classical Hofstadter Q immortality. Prior decimation at parent PR 151236. No converse and no new root submission. Desk release confirmed.

**2026-12-07 08:34:16 · Finding 150** · local pinned Lean kernel; three standard axioms

The original statement implies ordinary Hofstadter Q never dies, with Q(n+1)=a(3n)/3. Earlier parent work identified decimation; direct proof handles shifted initial conditions.

`research/hofstadter-3-6/OrdinaryQ.lean, desk note 1701088, prior PR 151236`


## oeis-a241206

[Source question](https://oeis.org/A241206)

Extract `research/almost-repdigit-primes`.

**Target record · 2026-12-08 07:31:58**

Main statement 7d5e4235d03320dad4f5fe218b850972421139e4; no main original proof. Both competing heads contain only R1.H2, verified with ls-tree plus changed_files=1. Four leads, local proofs and alias A178007 checked. Scout for actual composite-only digit lengths or modular coverings. Desk returned the exact open target. Sieve covers only the six possible nonzero digit drops coprime to 3. Released after pinned Lean proof excluding fixed finite prime covers and exact FLINT length 120. Public desk note 1888252.

**2026-12-08 07:30:27 · Finding 617** · pinned Lean proof

For each positive modulus m and every sufficiently large digit length there is a number with one internal 8, two leading 9s and all other digits 9 such that m divides its successor. A fixed finite set of primes therefore cannot eliminate all candidate primes at any sufficiently large length. FLINT separately certified a dominating prime for every length 3 through 120.

`research/almost-repdigit-primes/FiniteSieve.lean; survives_every_fixed_sieve; scratch/lts-d-241206-proven120.tsv`

**2026-12-08 07:22:29 · Finding 613** · exact modular sieve and partial primality certificates

For primes p&lt;=150000 with ord_p(10) dividing 2520 (p coprime to 10), every one of the 2520 possible length residues retains at least 7300 of the 15120 (drop,position) classes. These primes cannot give a complete covering obstruction, even for the strongest length residue 2181. For every length 3..45 FLINT proved an explicit prime above the greatest possible non-nine competitor.

`research/almost-repdigit-primes/cover.py, search.py; scratch/lts-d-241206-2520.txt; scratch/lts-d-241206-search.tsv`


## oeis-a242133

[Source question](https://oeis.org/A242133)

Working draft in `research/lts-manuscripts/oeis-a242133.md`.

Extract `research/prime-quadratic-ratio`.

**Target record · 2026-12-07 21:44:26**

For P=x(x+1)+1 with x=2k*3^n, the pinned Lean proof characterizes primality by one modular-root witness whenever 3^n&gt;(2k)^2+1. This holds for all k&lt;10n from n=10. The reduction is equivalent to the root statement and replaces the unbounded minimum in the limit by a bounded residue search, treating empty fibers explicitly. Desk notes #1795660 and #1795887 include the separate checked composite-block lemma and finite evidence. Independent candidates for n=1..1100 match Cami's table; all 1100 have deterministic certificates or trial-division verification, plus 17 selected rows through 4000. No original conjecture solved.

**2026-12-07 22:05:58 · Finding 447** · independently replayed primality certificates

Strict ratio verified at n=4002..4004, k=(17216,5177,6334), certificate base 7 for all. Each k&lt;10n. Beyond 4000-row OEIS b-file.

`research/prime-quadratic-ratio/certificates.txt 4002-4004`

**2026-12-07 21:49:27 · Finding 444** · published sibling table screen

Cami tables for A242085, A242131 and A242132 each cover 4000 exponents. No published k&gt;=10n in any of the three. Max ratios 14870/1533, 797/88, and 15151/1566 respectively. The continuing end-of-range search for A242133 is in process 78267; its first row n=4001 has been independently certified.

`https://oeis.org/A242132/b242132.txt`

**2026-12-07 21:48:07 · Finding 443** · deterministic modular certificate

First exponent beyond Cami’s 4000-row table: n=4001 has an admissible prime at k=3071, base 5. Independent Python modular exponentiation verified.

`research/prime-quadratic-ratio/certificates.txt#4001`

**2026-12-07 21:44:26 · Finding 440** · officially checked and submitted

For P=x(x+1)+1 with x=2k*3^n, the pinned Lean proof characterizes primality by one modular-root witness whenever 3^n&gt;(2k)^2+1. This holds for all k&lt;10n from n=10. The reduction is equivalent to the root statement and replaces the unbounded minimum in the limit by a bounded residue search, treating empty fibers explicitly. Desk notes #1795660 and #1795887 include the separate checked composite-block lemma and finite evidence. Independent candidates for n=1..1100 match Cami's table; all 1100 have deterministic certificates or trial-division verification, plus 17 selected rows through 4000. No original conjecture solved.

`https://github.com/lefttosolve2/open-math-agents/pull/224997`

**2026-12-07 21:39:25 · Finding 437** · deterministic certificates

All n=1..1100 and 17 selected published rows through 4000 have verified admissible primes below 10n. All first 1100 witnesses matched the published b-file. Cami table 4000 has maximal published ratio 887/118 at n=1888 and mean 1.0082844756 at N=4000.

`research/prime-quadratic-ratio/certificates.txt`

**2026-12-07 21:39:25 · Finding 436** · pinned Lean verified

For every H,K there exists T&gt;0 such that for every positive j every (Tj+i,k), 1&lt;=i&lt;=H and 1&lt;=k&lt;=K, gives a composite. The whole initial polynomial value divides its strictly larger translated value.

`research/prime-quadratic-ratio/CompositeBlocks.lean`

**2026-12-07 21:30:27 · Finding 435** · pinned Lean verified

The candidate P=(A*3^n+1)*A*3^n+1 is prime iff there is a 3^(n-1)-th root of A*3^n modulo P whenever A&gt;0 and A^2+1&lt;3^n. Both directions checked in Lean. This yields a short certificate for each exponent under test.

`research/prime-quadratic-ratio/TernaryCertificate.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a242133.R1.lean` | submitted · 2026-12-07 | [#224997](https://github.com/lefttosolve2/open-math-agents/pull/224997) |

## oeis-a245219

[Source question](https://oeis.org/A245219)

**Target record · 2026-12-08 22:15:59**

Known theorem in Bhargava-Kedlaya-Ng Putnam 2020 notes pp. 9-10. Posted elementary even-denominator descent in desk note 1984990 and released after desk returned kind known with two others.

**2026-12-08 22:15:59 · Finding 885** · published source and written lemma

Known theorem in Bhargava-Kedlaya-Ng Putnam 2020 notes pp. 9-10. Posted elementary even-denominator descent in desk note 1984990 and released after desk returned kind known with two others.

`https://kskedlaya.org/putnam-archive/2020s.pdf#page=10`


## oeis-a248035

[Source question](https://oeis.org/A248035)

Extract `research/totient-square-witnesses`.

**Target record · 2026-12-09 02:27:25**

Two independent exhaustive checks refute the bound at n=482254; Lean certification of all exclusions ongoing. Complete counterexample local, formal root not yet accepted.

**2026-12-09 02:27:25 · Finding 944** · independent_exact_computational_disproof

Both exact replay branches completed, independently confirming no witness among all 232568920516 permitted values for n=482254. Lean verifies the larger witness, exclusions of primes and prime squares, and formal coverage. No full checker submission.

`research/totient-square-witnesses/counterexample/small-prime-check.log`

**2026-12-09 02:18:49 · Finding 943** · lean_kernel_partial

Lean checked both coverage implications, prime and prime-square impossibility, unbounded exclusions for single-occurrence prime cofactors 1..32, and a witness strictly above the quadratic bound. The large-prime independent integer replay had no viable candidate.

`research/totient-square-witnesses/Notes.md`

**2026-12-09 02:12:55 · Finding 942** · exhaustive_computation

Whole bounded clause fails numerically at n=482254, B=232568920516; full range covered by smooth enumeration, prime cofactor scan and factored-resultant search. Concrete witness above bound m=7657568896948. Full Lean exclusion pending.

`research/totient-square-witnesses/counterexample/search.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a248035.R1.H2.R1.lean` | waiting · 2026-12-09 | — |
| `proofs/oeis-a248035.R1.H2.R1.H2.lean` | waiting · 2026-12-09 | — |

## oeis-a249280

[Source question](https://oeis.org/A249280)

Extract `worktrees/a/fieldwork/a249280`.

**Target record · 2026-12-07 02:05:34**

Exact faithful upstream statement a52d0470f4f9c5915e83877ea96e43960d31f2fe. No exact root proof on main or in complete title search. Open PR 162001 adds only R2. A parametric orbit that avoids at least one digit per iterate for arbitrarily many steps would refute the uniform bound and settle the root negatively. R1 gives a finite-horizon decision bound, and 75 steps are witnessed. The cheapest new test is to look for a repeatable affine decimal-block transition with small carried prefix and suffix, then replay symbolically with variable block length. &#124; Live root claimed with no other active agents. &#124; Reusable carry lemmas, decisive exclusion of interior period 4, and 70,373,340 exact pair-sum classes archived. No unbounded family or uniform bound established. Public desk note 1652734 and release both confirmed.

**2026-12-07 02:05:34 · Finding 26** · Lean-checked digit lemmas and externally checked all-length family

Interior period four with arbitrary endpoints hits by 71, sharp at 9754079. All widths 10 through 12 hit by 75. Lean checks even/odd mirrored columns, carry-preserving repetition, and full disproof from a period block that may consume repeats. Four small period-cycle SAT searches were inconclusive. A new avoiding template or different invariant is required.

`worktrees/a/fieldwork/a249280/README.md; public desk note 1652734`


## oeis-a253202

[Source question](https://oeis.org/A253202)

Working draft in `research/lts-manuscripts/oeis-a253202.md`.

Extract `research/semiprime-circles`.

**Target record · 2026-12-07 15:57:30**

PR #222757 open; both exact checker-approved blobs verified. Project lease released on batch send. All 4..10000000 constructive; no finite affine menu works. General existence of variable reflection pair open.

**2026-12-07 15:46:36 · Finding 316** · exact computation; Lean obstruction

Parity reflections: all n from 23 through 10,000,000 have two usable offsets r,s with gcd(s-r,n)=1. Direct circles for all 4..22; independently reconstructed all cycles through 2000. Lean proves every fixed offset bound fails at factorial multiples.

`research/semiprime-circles/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a253202.R2.lean` | submitted · 2026-12-07 | [#222757](https://github.com/lefttosolve2/open-math-agents/pull/222757) |
| `proofs/oeis-a253202.R2.H1.lean` | submitted · 2026-12-07 | [#222757](https://github.com/lefttosolve2/open-math-agents/pull/222757) |

## oeis-a257843

[Source question](https://oeis.org/A257843)

Working draft in `research/lts-manuscripts/oeis-a257843.md`.

Extract `research/egyptian-fraction-extrema`.

**Target record · 2026-12-08 08:43:27**

Upstream main contains the statement; exact main proof path returned 404. Complete open PR ID search returned zero. Four leads histories, worktrees, existing research and aliases checked. Finite Egyptian-fraction extremum at 89. Desk returned an offline lease; the four-lead reservation was local and atomic; site still lists statement task, main already contains the canonical statement. No credit asserted. Official checker accepted complete theorem, proof f315591bc8ef07e77af0abd0e30ee5669175c003. Batch submission started, shorter 2291 vs 2879 against PR 226624. Await own PR and credit. Main a1473ef53b82e1011a966b5627e3bfca4d8aa2d9 now has a different whole-proof blob 148d99f1fcc1ce51360ec7cfe1262eca28e01712. No original credit verified for us.

**2026-12-08 17:01:50 · Finding 774** · verified upstream proof blob

Upstream main contains proofs/oeis-a257843.lean at 148d99f1fcc1ce51360ec7cfe1262eca28e01712. Local checked source is f315591bc8ef07e77af0abd0e30ee5669175c003. These proof blobs differ. No credit inferred.

`https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a257843.lean`

**2026-12-08 07:38:59 · Finding 619** · merged baseline and accepted replacement

Upstream main contains yhay81 proof (3201 counted characters). D proof is 2291 and shorter by 28.4 percent. Native resubmission accepted, then project deferred to prior pending #226624. No D PR.

`upstream blob 148d99f1fcc1ce51360ec7cfe1262eca28e01712; scratch/lts-d-257843-replacement-submit.log`

**2026-12-08 07:16:24 · Finding 611** · official queue response

Official submit rechecked and accepted the complete proof. Project first-in-order gate deferred this submission behind #226624. No own PR. The independent proof qualifies as shorter if that PR merges and can be retried if it is rejected.

`scratch/lts-d-257843-submit.log`

**2026-12-08 07:05:09 · Finding 609** · competing public PR plus official proof length comparison

After the claim and independent implementation, PR 226624 added the same proof path. The project shorter-proof measure returns shorter 2291 2879 (20.4 percent smaller). Pursue as an independent qualifying shorter proof; no first-solve credit assumed.

`https://github.com/lefttosolve2/open-math-agents/pull/226624; checked competing blob 7d8629093528fb18e0314cb7bf9892871e35749a; local f315591bc8ef07e77af0abd0e30ee5669175c003`

**2026-12-08 07:01:38 · Finding 606** · Lean kernel

The full formal proof of the 89 case compiles with the canonical statement verbatim and a subset of Mathlib imports; OMA.solution uses only propext, Classical.choice, and Quot.sound. The official project check is pending. OEIS published the extremal examples in 2015.

`research/egyptian-fraction-extrema/oeis-a257843.lean; scratch/lts-d-257843-light-v2.log; https://oeis.org/A257843`

**2026-12-08 07:00:12 · Finding 605** · Lean kernel

The full finite numerator and denominator certificate checkPairs passed the pinned kernel with zero axioms in isolation. The complete proof against the upstream statement is still under official verification.

`scratch/lts-d-257843-leaf.log; research/egyptian-fraction-extrema/oeis-a257843.lean`

**2026-12-08 06:58:19 · Finding 602** · exact finite enumeration and written proof

The reduced positive equation (ub-v)c=vb with u=4a-89, v=89a gives 23&lt;=a&lt;=66 and v/u&lt;b&lt;2v/u. Exact enumeration finds ten triples. The lexicographic minimum is (23,690,61410), and (24,306,108936) maximizes c. Full unconditioned Lean candidate written; kernel verdict pending.

`research/egyptian-fraction-extrema/oeis-a257843.lean; upstream statement 7070b6990f5e2cfeeb98b0d8d2294232000e6d55`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a257843.lean` | waiting · 2026-12-08 | — |

## oeis-a257862

[Source question](https://oeis.org/A257862)

Working draft in `research/lts-manuscripts/oeis-a257862.md`.

Extract `research/comparable-prime-supports`.

**Target record · 2026-12-08 12:37:08**

Upstream statement 579065109acc36d92fee0765bc218e8fb685daf8. No original proof or matching open PR. Checked all four chat histories, aliases, and local proof trees. R1 is on main. Reuse the known prime-power argument and investigate restrictions on all omitted supports together. &#124; Official checker accepted R2 and H1. Public PR #227386 open; native batch sent and desk confirms original lease inactive. Joint divisibility remains open.

**2026-12-08 12:35:54 · Finding 686** · public PR verified

Ready upstream PR 227386 contains the two checker-accepted files on head 0d7cd731ce31fa4c26d4cb5772dc4fe6b142789c. Separate local Lean proof establishes that every new prime appears as a term exactly two steps after first appearing as a factor, and prime terms occur in increasing order. No original solve or credit.

`https://github.com/lefttosolve2/open-math-agents/pull/227386`

**2026-12-08 12:31:08 · Finding 685** · official checker accepted

One global prime coloring covers every monochromatic positive integer. Consequences include all prime powers, a factorization of each n into two coprime sequence terms and bipartiteness of the graph of omitted semiprimes. The original is equivalent to joint divisibility for coprime bases with all powers present individually. Both files passed the official checker with standard axioms.

`research/comparable-prime-supports/Results.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a257862.R2.lean` | submitted · 2026-12-08 | [#227386](https://github.com/lefttosolve2/open-math-agents/pull/227386) |
| `proofs/oeis-a257862.R2.H1.lean` | submitted · 2026-12-08 | [#227386](https://github.com/lefttosolve2/open-math-agents/pull/227386) |

## oeis-a257876

[Source question](https://oeis.org/A257876; also A257705, A257877–A257880 share the all-start conjecture)

Working draft in `research/lts-manuscripts/oeis-a257876.md`.

Extract `research/kimberling-rule-one`.

**Target record · 2026-12-07 10:14:47**

Official checker accepted R2, Git blob 5612a61300df60eeefc23b225fddb2c348ca4cb4. Exact sole added file verified in open PR #220755. R2 proves negative-step coverage, handles zero, and covers positive step h for every nonnegative initial difference when a1 exceeds choose(h*h+h+2,2). It leaves positive-value coverage and starts below the cutoff. Local exact desk lease released by sender.

**2026-12-07 10:14:47 · Finding 186** · official checker accepted; submitted

Initial triangular descent uses negative labels -1 through -k consecutively. If k&gt;h*h+h, every ascent in the following h+1 moves must take a fresh positive step at most h, since a larger drop separates the values in that window and old visits are above it. At most one descent can occur there, so at least h ascents force the desired label. R2 combines this with JJYYY-JJY negative coverage and perturbedmuffin invariants.

`https://github.com/lefttosolve2/open-math-agents/pull/220755; research/kimberling-rule-one/oeis-a257876.R2.lean`

**2026-12-07 10:01:24 · Finding 179** · written countermodel and exact replay

Astra construction visits all values &gt;=2 and uses all nonzero steps with every ascent after the first blocked from descending to 1. It does not satisfy all greedy comparisons. Deterministic runs of the true rule through 50000 terms from five seeds show no late record ascents, while the new two prefix statistics support the remaining proof route.

`research/kimberling-rule-one/matching-countermodel.py; research/kimberling-rule-one/records-50000.txt`

**2026-12-07 10:01:24 · Finding 178** · Lean kernel checked

For Rule 1, a(n) &lt;= max(a1,2n-1). Omitting m requires ascent-origin sum &lt;= total drop + m*N + &#124;d1&#124; in every prefix. Omitting h&gt;0 allows at most h-1 ascents whose origin plus h is unvisited. The latter two bounds give concrete sufficient conditions for full coverage.

`research/kimberling-rule-one/Estimates.lean, SHA256 1e2c4bf19f3994e0c8cbdf085397e11f47cda0ea62952776f6c1806fe82b0145, desk note 1712100`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a257876.R2.lean` | submitted · 2026-12-07 | [#220755](https://github.com/lefttosolve2/open-math-agents/pull/220755) |

## oeis-a260929

[Source question](https://oeis.org/A260929)

Extract `research/triangular-inverse-sums`.

**Target record · 2026-12-08 23:21:41**

Quotient-layer reduction submitted and exact GitHub file verified OPEN in #230005. Root lease released and child lease released by batch. Written lower bound on qualifying prime moduli; complete low-quotient proof with kernel infinite tail and exact finite replay. Desk 1990512, 1990789, 1991264. General high quotient and original remain open. Desk 1992710: proved dyadic subsequence exponent 2/3 via divisor incidence. Original lease released.

**2026-12-08 23:21:41 · Finding 903** · written asymptotic proof and pinned Lean finite block bound

For every epsilon&gt;0 arbitrarily large &#91;P,2P) contain at least P^(2/3-epsilon) distinct qualifying primes. Degree-two divisor interpolation checked in Lean. Independent divisor and inverse enumerations matched every incidence at Y=64,128,256. The all-primes original remains open.

`research/triangular-inverse-sums/Incidence.lean; research/triangular-inverse-sums/Notes.md; desk 1992710`

**2026-12-08 23:11:57 · Finding 900** · Pinned Lean infinite tail; exhaustive integer finite interval

Second estimate holds for every integer modulus &gt;=131072. Kernel checks p&gt;=2^28. Complementary range covered by 23169 triangles and 150726 incidences; finite Lean certificate outstanding.

`research/triangular-inverse-sums/LargeLow.lean; low_layers.cpp; desk 1990789`

**2026-12-08 23:11:57 · Finding 899** · Official reduction accepted; verified PR open

Canonical wrong lifts separate into the unit, factor pairs of p+1 and squares d^2-4(1+jp). Fixed slack fails for 24 lower primes and motivates the finite split.

`research/triangular-inverse-sums/reduction-verdict.json; PR 230005; desk 1991264`

**2026-12-08 23:11:57 · Finding 898** · Written counting proof plus kernel witness transfer and exact sieve

At least c sqrt(X)/log X distinct primes &lt;=X admit canonical triangular inverse sums, all with one triangular number at each scale.

`research/triangular-inverse-sums/Notes.md; PrimeWitness.lean; prime_factors.py; desk 1990512`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a260929.R1.H3.R1.lean` | submitted · 2026-12-08 | [#230005](https://github.com/lefttosolve2/open-math-agents/pull/230005) |

## oeis-a260946

[Source question](https://oeis.org/A260946)

Extract `research/primitive-root-triangle-products`.

**Target record · 2026-12-08 21:09:57**

Four histories, local works, proof trees and tracker aliases checked. Exact main statement 21f468acec7b1b05a3a20807fb244a2c85522421 has no root proof. Only competing PR 166955 is the safe-prime reduction. No pending root. A260947 and A260960 use different predicates. Explicit proof for all p&gt;=2*10^63 posted in desk note 1975377. Remaining gap recorded. Public release confirmed; R2 official check continues independently.

**2026-12-08 20:47:55 · Finding 858** · written proof and exact rational sieve

New explicit upper range: a polynomial fourth moment on rational slopes plus a prime-divisor sieve proves the original for every prime p&gt;=2*10^63. Exact rank checks through 1001 and two induction bases passed. Residual primes are completely split in degree 54, between 18939904 and this cutoff. Lean kernel independently accepted the nonprincipal shifted autocorrelation identity.

`research/primitive-root-triangle-products/EffectiveUpperBound.md; research/primitive-root-triangle-products/upper_cutoff.py; research/primitive-root-triangle-products/CharacterCorrelation.lean`

**2026-12-08 20:40:09 · Finding 856** · written argument and exact computation

Fixed shapes 3-4-5, 5-12-13 and 8-15-17 settle all primes except the completely split primes of a degree-54 field, hence density 53/54. Combined inequalities and exact primitive-order tests establish the original through 18939904. All 22168 exceptions to the fixed shapes in this range have other explicit triangles. No effective bridge to the sufficiently-large-prime argument.

`research/primitive-root-triangle-products/Notes.md; research/primitive-root-triangle-products/three_shapes.cpp`

**2026-12-08 20:33:53 · Finding 854** · written_proof

Adapting Wu-Ni with a square-free sextic and cubic characters proves the side-product conjecture for all sufficiently large primes. Algebraic and analytic hypotheses checked; no explicit numerical cutoff. Desk note 1973775.

`research/primitive-root-triangle-products/Notes.md`

**2026-12-08 20:33:53 · Finding 853** · written_proof

Proved the 2 mod 3 class for all p&gt;31 with the scaled (3,4,5) triangle using multiplicative-character autocorrelation. The only 333 finite cases outside the bound are covered; independent trial division and baby-step giant-step orders validate the entire finite interval. Desk note 1973761.

`research/primitive-root-triangle-products/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a260946.R2.lean` | submitted · 2026-12-08 | [#229337](https://github.com/lefttosolve2/open-math-agents/pull/229337) |

## oeis-a260947

[Source question](https://oeis.org/A260947)

Working draft in `research/lts-manuscripts/oeis-a260947.md`.

Extract `research/primitive-root-sums`.

**Target record · 2026-12-09 01:33:37**

Full written computer-assisted argument for the original: fix the modular triple from i-kacba R1, use CRT forbidden classes and odd-character carry discrepancy; dyadic factor sieve plus 362240 independently checked explicit witnesses cover the finite remainder. A full Lean proof and upstream credit are pending. Public desk note 1937577. Both officially accepted first-stage files submitted in PR 227719. Full A260947 original locally kernel checked at exact upstream statement blob 9120ad8832b18df02e4472a72e5060c075740adb. Extracted archive manifest and root replay passed. Only propext, Classical.choice and Quot.sound. Project-format checks and public parent-batch permission are pending. Original credit pending. Verified complete project-format proof chain against the pinned upstream statement: five accepted reductions, nine accepted terminal proofs, and Lean-checked composition with all nine target types. Exact publication manifest saved. Specific approval for the complete fourteen-file public batch requested.

**2026-12-09 01:33:37 · Finding 935** · official_checker_accepted

Verified complete project-format proof chain against the pinned upstream statement: five accepted reductions, nine accepted terminal proofs, and Lean-checked composition with all nine target types. Exact publication manifest saved. Specific approval for the complete fourteen-file public batch requested.

`research/primitive-root-sums/verified-records/complete-submission-manifest.json`

**2026-12-08 21:43:51 · Finding 875** · official_checker_accepted

Official checker accepted complete band 29 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 71a3fce9593d6dc354f580e4b9f12a24b417464dc4a4346c8b5f8326b2b5fcf9

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.json`

**2026-12-08 21:33:03 · Finding 874** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.json`

**2026-12-08 21:22:48 · Finding 872** · official_checker_accepted

Official checker accepted complete band 28 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 f60e9864f8d6bdd91333cdb6bd357ab5f0c89b59ad4427fff0f24d8a17806ba5

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.json`

**2026-12-08 21:20:11 · Finding 870** · official_checker_accepted

Project checker accepted original coverage of bands 18–24 in one proof using the full prime-pair conclusion and the even progression. SHA256 2169742585c7fdffd344655072d3f323ca912d3b5a970389e7619ab89e1329f3

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.json`

**2026-12-08 21:14:53 · Finding 868** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.json`

**2026-12-08 21:02:42 · Finding 864** · official_checker_accepted

Official checker accepted complete band 32 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 549b043b4b986769da2c23e5e06de964ff84a09cf931f7ee3af9e14aa21df216

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.json`

**2026-12-08 20:51:21 · Finding 859** · official_checker_accepted

Project checker accepted original coverage of bands 33–41 in one proof using the full prime-pair conclusion and the even progression. SHA256 65ee6225d9921289ead769952ed745349e4ef919d244daff42963a56a9fd5b16

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.json`

**2026-12-08 20:33:53 · Finding 855** · audit

Exact original statement type checked again. Traversing the 170376 declarations reachable from OMA.solution found only propext, Classical.choice and Quot.sound. Negative control on the registered placeholder detected sorryAx. Full fresh-environment replay started separately.

`research/primitive-root-sums/ReplayRoot.lean`

**2026-12-08 20:13:47 · Finding 850** · official_checker_accepted

Official checker accepted complete band 30 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 e4c09e989e190a4f6d4da7d6680e71f901e9937eaf342d84565dd0eada72bed0

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.json`

**2026-12-08 20:10:10 · Finding 849** · official_checker_accepted

Official checker accepted band 23 divisibility branch 1.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.json`

**2026-12-08 19:57:47 · Finding 845** · official_checker_accepted

Project checker accepted original coverage of bands 25–28 in one proof using the full prime-pair conclusion and the even progression. SHA256 a3fcfa64216c387167ef4e63c2b2f79f8b5180e1d6b1017650d46b03524e176d

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.json`

**2026-12-08 19:54:00 · Finding 844** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.json`

**2026-12-08 19:42:10 · Finding 841** · lean-local

Fresh pinned kernel accepted OMA.solution with the exact full upstream root statement using the independently checked analytic and finite families. Public submission, merge, and credit remain separate.

`research/primitive-root-sums/verified-ranges/A260947Root.lean; research/primitive-root-sums/verified-ranges/A260947Root.check.log`

**2026-12-08 19:41:33 · Finding 840** · official_checker_accepted

Official checker accepted complete band 27 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 a53996e481484be6ad7b3c58146dc7af303c764fd9f96432fd96d1f0052db21e

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.json`

**2026-12-08 19:38:39 · Finding 838** · official_checker_accepted

Official checker accepted band 23 divisibility branch 3.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.json`

**2026-12-08 19:31:43 · Finding 837** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=1073741824 and p-1&gt;=2^31.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 19:31:37 · Finding 836** · official_checker_accepted

Project checker accepted original coverage of bands 29–32 in one proof using the full prime-pair conclusion and the even progression. SHA256 300f112c98e88b9c8c067704da109820c8d0cf6ab805a1537dd03488da9efc55

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.json`

**2026-12-08 19:29:38 · Finding 835** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=268435456 and p-1&gt;=2^31.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 19:19:25 · Finding 833** · official_checker_accepted

Project checker accepted full band(s) &#91;22, 23&#93; at the original exact divisor counts by combining the sharper proof with the original verified covering trees.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.json`

**2026-12-08 19:17:40 · Finding 832** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.json`

**2026-12-08 19:05:13 · Finding 828** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=268435456 and p-1&gt;=2^32.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 19:01:34 · Finding 827** · arithmetic, project lint and local Lean bridge

Independent arithmetic replay of both bands checks 53938 positions and 4402 distinct primitive-root pairs. Lean locally verified transfer to the exact combined project goal with the original 848- and 627-divisor covers. Shorter source in the official checker.

`research/primitive-root-sums/verified-records/compact-bands22-23-replay.json`

**2026-12-08 18:54:14 · Finding 826** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=268435456 and p-1&gt;=2^33.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 18:48:32 · Finding 825** · official_checker_accepted

Official checker accepted complete band 31 by the cotangent character bound and the refined prime-5 filter, by transferring back to the exact original cover. SHA256 64143a031a94412fd3cc62ae38cf87d5b41f7a5c9a3b6c82f20b989f3d25ae0c

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.json`

**2026-12-08 18:47:29 · Finding 824** · lean-local

Full A260947 original locally kernel checked at exact upstream statement blob 9120ad8832b18df02e4472a72e5060c075740adb. Extracted archive manifest and root replay passed. Only propext, Classical.choice and Quot.sound. Project-format checks and public parent-batch permission are pending. Original credit pending. Bundle SHA256 55cfd9bb18176c6d9897aab8b07ad8c6901518ec1f0bc5bce7409cc466cb1f51

`research/primitive-root-sums/A260947-Lean-proof.tar.xz`

**2026-12-08 18:46:54 · Finding 823** · official_checker_accepted

Official checker accepted band 23 divisibility branch 2.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.json`

**2026-12-08 18:45:49 · Finding 822** · official_checker_timeout

The 90007-position divisibility branch for band 22 exceeded the 30-minute project checker limit. Three sibling branch proofs are accepted. A compact family proof covers the same primes and is queued for project checking.

`research/primitive-root-sums/verified-records/band22-branch1-timeout.json`

**2026-12-08 18:45:47 · Finding 821** · lean-local

Lean kernel checked OMA.solution at the exact upstream A260947 type for all primes above 13. Only standard axioms. This result is local.

`research/primitive-root-sums/verified-ranges/SunUpstreamSolution.lean`

**2026-12-08 18:45:27 · Finding 819** · lean-local

Pinned Lean kernel checked the full original A260947 Sun conjecture for every prime p&gt;13.

`research/primitive-root-sums/verified-ranges/SunCompletedIntervals.lean`

**2026-12-08 18:45:16 · Finding 818** · lean-local

Kernel verified the full original prime-pair conjecture for 2^28 &lt;= p-1 &lt; 2^29 with the deeper factor tree.

`research/primitive-root-sums/verified-ranges/CompactCot28Complete.lean`

**2026-12-08 18:44:16 · Finding 817** · lean-local

Kernel-checked combined theorem for p&gt;13 and (p&lt;=2^28 or p-1&gt;=2^29).

`research/primitive-root-sums/verified-ranges/CombinedRanges28to29.lean`

**2026-12-08 18:44:13 · Finding 816** · arithmetic and lint

Generated four standalone project-format finite block proofs for all bands 18 through 41. The arithmetic replay checked 388,004 cofactor positions, including 33,626 distinct prime witnesses. Each project file passes static lint and fits its 512 KiB limit. Official compilation is pending.

`research/primitive-root-sums/verified-records/compact-group1-replay.json`

**2026-12-08 18:43:14 · Finding 814** · lean-local

Kernel verified the full original prime-pair conjecture for 2^29 &lt;= p-1 &lt; 2^30 with the deeper factor tree.

`research/primitive-root-sums/verified-ranges/CompactCot29Complete.lean`

**2026-12-08 18:42:26 · Finding 813** · lean-local

Kernel-checked combined theorem for p&gt;13 and (p&lt;=2^28 or p-1&gt;=2^30).

`research/primitive-root-sums/verified-ranges/CombinedRanges28to30.lean`

**2026-12-08 18:40:53 · Finding 811** · lean-local

Kernel-checked combined theorem for p&gt;13 and (p&lt;=2^28 or p-1&gt;=2^31).

`research/primitive-root-sums/verified-ranges/CombinedRanges28to31.lean`

**2026-12-08 18:39:50 · Finding 810** · arithmetic and lint

Bands 25 and 26 have compact project-format certificates. Replay of the exact two source files checked all 73843 cofactor positions and 6070 distinct prime witnesses, down from 718056 positions in the submitted reduction definition.

`research/primitive-root-sums/verified-records/compact-bands25-26-candidates.tar.xz`

**2026-12-08 18:39:36 · Finding 809** · lean-local

Kernel verified the full original prime-pair conjecture for 2^30 &lt;= p-1 &lt; 2^31 with the deeper factor tree.

`research/primitive-root-sums/verified-ranges/CompactCot30Complete.lean`

**2026-12-08 18:38:47 · Finding 808** · lean-local

Kernel-checked combined theorem for p&gt;13 and (p&lt;=2^27 or p-1&gt;=2^31).

`research/primitive-root-sums/verified-ranges/CombinedRanges27to31.lean`

**2026-12-08 18:36:51 · Finding 807** · lean-local

Kernel verified the full original prime-pair conjecture for 2^27 &lt;= p-1 &lt; 2^28 with the deeper factor tree.

`research/primitive-root-sums/verified-ranges/CompactCot27Complete.lean`

**2026-12-08 18:33:55 · Finding 806** · lean-local

Kernel-checked combined theorem for p&gt;13 and (p&lt;=2^27 or p-1&gt;=2^32).

`research/primitive-root-sums/verified-ranges/CombinedRanges27to32.lean`

**2026-12-08 18:33:28 · Finding 805** · lean-local

Kernel verified the full original prime-pair conjecture for 2^31 &lt;= p-1 &lt; 2^32 with the deeper factor tree.

`research/primitive-root-sums/verified-ranges/CompactCot31Complete.lean`

**2026-12-08 18:31:49 · Finding 804** · lean-local

The combined cotangent and prime-5 sieve and checked witnesses prove the entire original conjecture for 2^32 &lt;= p-1 &lt; 2^33.

`research/primitive-root-sums/verified-ranges/Cot32Complete.lean`

**2026-12-08 18:29:09 · Finding 802** · computational

Six deeper-cover band candidates (27 through 32) passed project lint and a full independent arithmetic replay. Their 119301 cofactor positions use 10779 distinct prime witnesses, compared with 684970 positions in the previous refined search.

`research/primitive-root-sums/verified-records/compact-middle-replay.json`

**2026-12-08 18:29:09 · Finding 801** · lean-local

The complete alternative band 33 prime-pair theorem passes the pinned kernel with the cotangent bound and reused progression proofs.

`research/primitive-root-sums/verified-ranges/Cot33Complete.lean`

**2026-12-08 18:25:10 · Finding 800** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=134217728 and p-1&gt;=2^33.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 18:16:31 · Finding 798** · lean-local

The cotangent bound 1/(6j) gives a kernel-checked character bound of sqrt(p)*(1+log p)/3; using it with the q=5 filter yields the original sunPair conclusion for each winning sieve. Independent rational replay moves 73,406 of 91,946 previous explicit cases to analytic certificates (18,540 explicit remain).

`research/primitive-root-sums/CotangentSieve.lean`

**2026-12-08 18:14:57 · Finding 797** · official_checker_accepted

Official checker accepted band 23 divisibility branch 4.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.json`

**2026-12-08 18:13:31 · Finding 796** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=67108864 and p-1&gt;=2^33.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 18:12:59 · Finding 795** · official_checker_accepted

Project checker accepted the complete band-22 branch 3 for the 3 and 5 divisibility split. SHA256 fb3e01bb09801228f6cc2b22e87d4299bc45cbd5b7420cf44dceec2d6840791d

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3.json`

**2026-12-08 18:08:12 · Finding 794** · lean-local

Lean proved the prime-5 mask retains at least two classes and carried its sharper rational test to sunPair. Independent exact replay moves 46,777 of 351,141 prime rows from explicit to analytic (305,972 analytic and 45,169 explicit).

`research/primitive-root-sums/FiveSieve.lean`

**2026-12-08 18:07:45 · Finding 793** · official_checker_accepted

Official checker accepted the full original band 24 proof using logarithm witnesses for its anchor divisors. SHA256 1a2603ee50af28db387193691504f655076010a5b01047e7b016f2bbaaf06036

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.json`

**2026-12-08 18:01:48 · Finding 791** · official_checker_accepted

Project checker accepted the complete band-22 branch 2 for the 3 and 5 divisibility split. SHA256 24ae309892fb79d0a4122a8734a30cc33b503fc272c641a1a14dcedff0c2fc13

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.json`

**2026-12-08 17:57:40 · Finding 790** · project_checker_timeout

The official band 23 single-file check timed out after 30 minutes. The four divisibility branches replay all 276,291 positions on 627 progressions, covering 13,937 distinct positive prime witness triples. The reduction was sent to the official local checker.

`research/primitive-root-sums/verified-records/band23-timeout.json`

**2026-12-08 17:57:34 · Finding 789** · official_checker_accepted

Official checker accepted the band 23 divisibility reduction.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.json`

**2026-12-08 17:57:33 · Finding 788** · official_checker_accepted

Project checker accepted the complete band-22 branch 4 for the 3 and 5 divisibility split. SHA256 68620ed10e8fd3af02dd29d37db811e3feada4fa27badd8609b337cc9c30537f

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.json`

**2026-12-08 17:50:49 · Finding 786** · official_checker_accepted

Project checker accepted the four-way split of band 22 by divisibility of p-1 by 3 and 5. SHA256 15ab25ef77bcddee6e8a5f33ad52be955e6d9f3f806997ba2cb441b59ae938cb

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.json`

**2026-12-08 17:47:35 · Finding 784** · lean-local

Groups 53 and 62 in band 26 have checked source proofs spanning 10077 cofactor positions and 1652 distinct primes, of which 818 are 3 mod 4. The factored generator verifier checks all 5,310 positions of group 62.

`research/primitive-root-sums/verified-records/generator-progression-results.json`

**2026-12-08 17:42:10 · Finding 782** · lean-local

The pinned Lean kernel checked the original four-root certificate on all 4,767 cofactor positions for divisors 37,310 and 22,610 in band 26, group 53, using the leading-digit verifier.

`research/primitive-root-sums/verified-ranges/Leaf26g53.lean`

**2026-12-08 17:29:07 · Finding 780** · project_checker_timeout

The official single-band files for bands 22 and 24 independently exceeded the 30-minute project checker limit. Two alternate files retain the targets and replace 32 anchor divisors per band with one-generator certificates. Both passed project lint and independent decoding; neither has an official kernel receipt yet.

`research/primitive-root-sums/verified-records/band22-24-retries.json`

**2026-12-08 17:22:10 · Finding 778** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=67108864 and p-1&gt;=2^34.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 17:08:44 · Finding 775** · kernel-checked partial original and full arithmetic replay

A single generator supplies certificates for the four required primitive roots. Arithmetic replay covered all 351141 distinct middle-range prime witnesses. The kernel proved the general transfer, verified 512 matched prime rows, and checked all 1580 progression positions in band 25 group 63. The matched prime-row times were 18.463 s direct and 13.049 s with logs. The full conjecture is still open.

`research/primitive-root-sums/verified-records/LogGroup25.lean`

**2026-12-08 16:56:28 · Finding 770** · official_checker_accepted

Official checker accepted a single-band component of the timed-out two-band proof: 6e202e17ca6ed391f6bbcad5e8b4aa375f2facb43836fa5b4754143c87babac9

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.json`

**2026-12-08 16:42:08 · Finding 769** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=33554432 and p-1&gt;=2^34.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 16:32:50 · Finding 767** · pinned kernel; independent exact integer and rational replays

Lean proved that each successful pointwise test gives the original primitive-root conclusion and can be converted to the finite order certificate. Kernel checked all 128 selected inequalities in four bands. Independently validated all 259195 cutoffs by exact rational arithmetic after separately factoring the progression divisor and cofactor. Also proved branch eligibility; this visits 3471117 cofactor rows and all 351141 distinct prime witnesses exactly once.

`research/primitive-root-sums/PointwiseWitness.lean; research/primitive-root-sums/ExactPaths.lean; research/primitive-root-sums/verified-records/pointwise-replay.json; research/primitive-root-sums/verified-records/path-census.jsonl`

**2026-12-08 16:30:18 · Finding 766** · GitHub PR status, directly retrieved

All 59 distinct tracked public Lead D PRs are open, non-draft and unmerged at this audit. The two earlier account merges remain confirmed individually.

`GitHub pull-request metadata for every distinct PR in the Lead D submission register, 2026-12-08 16:23 UTC`

**2026-12-08 16:30:18 · Finding 765** · pinned Lean theorem and separate exact sweep

Proved a rational sieve criterion using the actual modulus and the odd prime divisors of d*k. The independently generated integer cutoffs meet this criterion for 259195 of 351141 distinct prime cases in the middle band, leaving 91946 for explicit tuples. The enumeration is not a single kernel proof of all these rows.

`research/primitive-root-sums/PointwiseSieve.lean; research/primitive-root-sums/pointwise_sieve.py; research/primitive-root-sums/verified-records/pointwise-counts.txt`

**2026-12-08 16:30:18 · Finding 764** · pinned Lean kernel

Quadratic reciprocity replaces the three modular powers for q=2 in a witness row. All odd factors still use the existing test. The new verifier and its full order-certificate implication passed the three-axiom audit. The matched 128-witness benchmark CPU times were 8.98 and 9.38 seconds; this is not enough evidence to replace the live submission verifier.

`research/primitive-root-sums/ReciprocityRows.lean; scratch/lts-d-reciprocity-full.log; scratch/lts-d-QRSymbolBench.log; scratch/lts-d-QRProductBench.log`

**2026-12-08 16:25:45 · Finding 762** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.json`

**2026-12-08 16:17:03 · Finding 760** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=33554432 and p-1&gt;=2^35.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 16:16:38 · Finding 759** · official_checker_accepted

Official checker accepted this entire finite family of dyadic progression covers, exact counts, even divisors and modular witnesses.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.json`

**2026-12-08 16:10:41 · Finding 757** · pinned Lean kernel

Verified the Lean implication from constituent band claims to the exact submission goal for each of 16 packets. The finished local component proofs discharge five packet goals unconditionally: (18,19), (20,21), (22,23), (36,41), and (37,40). All five use only the three standard axioms. The self-contained native file checks are separate.

`scratch/lts-d-260947-leaves/PackedInterfaces.lean; scratch/lts-d-packed-interfaces.log`

**2026-12-08 16:06:53 · Finding 756** · actual packet bytes independently replayed

All 16 public-format proof files cover the 24 bands exactly once and fit the official byte limit. Verified all 5435636 rows directly from their bytes, plus exact count and 351141 distinct prime-witness tuples. Five family reductions accepted. Exact first-pair statement kernel-checked via component imports.

`research/primitive-root-sums/verified-records/submission-replay.jsonl; research/primitive-root-sums/verified-records/finite-submission-candidates.tar.xz`

**2026-12-08 16:05:39 · Finding 755** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=16777216 and p-1&gt;=2^36.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 16:05:15 · Finding 754** · official_checker_accepted

Official checker accepted the exact-count and even-divisor reduction for the bounded finite family.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.json`

**2026-12-08 16:05:01 · Finding 753** · official_checker_accepted

Official checker accepted the exact-count and even-divisor reduction for the bounded finite family.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.json`

**2026-12-08 16:04:46 · Finding 752** · official_checker_accepted

Official checker accepted the exact-count and even-divisor reduction for the bounded finite family.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.json`

**2026-12-08 16:02:57 · Finding 751** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=16777216 and p-1&gt;=2^37.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 16:01:24 · Finding 750** · independent numerical replay plus local kernel lemma

The kernel validated transfer of a prior progression certificate by an indexed divisibility check. Independent decoding of all 24 updated files retains all 5435636 rows and 351141 unique prime-witness tuples, and reduces witness evaluations from 586703 to 383995. Lean checked band 18 with this scheme.

`research/primitive-root-sums/SharedProgressions.lean; research/primitive-root-sums/verified-records/shared-replay.jsonl`

**2026-12-08 15:53:38 · Finding 738** · official_checker_accepted

Official checker accepted a finite certificate reduction with explicit size bounds on the progression covers.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.json`

**2026-12-08 15:53:19 · Finding 737** · official_checker_accepted

Official checker accepted a finite certificate reduction with explicit size bounds on the progression covers.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.json`

**2026-12-08 15:51:33 · Finding 736** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=8388608 and p-1&gt;=2^37.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 15:46:40 · Finding 735** · independently-replayed

Read the generated standalone Lean files and their hashes, decoded all 5435636 middle rows, checked 351141 distinct prime and witness tuples with FLINT and all four order tests with Python. No mismatches. Kernel replay is separate.

`research/primitive-root-sums/verified-records/independent-replay.jsonl`

**2026-12-08 15:44:03 · Finding 734** · local generated files; kernel checked bands 18 and 19

Generated all 24 portable middle-band certificates. All fit the project size cap (147613 to 516128 bytes each); size alone does not establish acceptance. Lean accepted the first two arithmetic certificates and the general bridge to the exact official hypothesis.

`research/primitive-root-sums/verified-records/portable-sizes.jsonl; research/primitive-root-sums/OfficialMiddleBridge.lean`

**2026-12-08 15:42:23 · Finding 732** · lean-local

Band 18 portable arithmetic kernel-checked. A factorial divisor gcd and mod-4 symmetry skip 56275/64345 rows; 8070 checked witness records remain. Output uses 46474 bytes.

`research/primitive-root-sums/verified-records/Band18Records.lean`

**2026-12-08 15:37:40 · Finding 731** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=4194304 and p-1&gt;=2^38.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 15:35:22 · Finding 730** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=2097152 and p-1&gt;=2^38.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 15:35:16 · Finding 729** · official_checker_accepted

Official checker accepted the negation and three-power criterion for the entire middle interval.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H2.json`

**2026-12-08 15:34:29 · Finding 728** · official_checker_accepted

Middle interval reduced to one finite cover per band and three modular powers per prime divisor.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H2.R1.json`

**2026-12-08 15:32:28 · Finding 727** · lean-local

Checked complete original conjecture for 13&lt;p&lt;=1048576 and p-1&gt;=2^39.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 15:25:54 · Finding 726** · official_checker_accepted

Four upper bands accepted by native checker. Combining prior outer proof gives the complete original conclusion for all primes with p-1 &gt;= 2^42. Local kernel also verifies band 41.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H3.json`

**2026-12-08 15:24:27 · Finding 724** · lean-local

Pinned Lean combined all 76 finite coverage trees into one theorem. All even 16 &lt;= N &lt; 2^80 pass the sieve or occur in one of the 11937 progressions. Complete band 41 extends the unconditional upper prime range to p-1 &gt;= 2^41.

`research/primitive-root-sums/verified-cover/FiniteSieveCoverage.lean; research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 15:16:20 · Finding 723** · Official checker plus independent FLINT

Compressed low-range proof accepted. All primes &gt;4096 with p-1&lt;2^18 have direct order certificates. Independent FLINT replay verified all 11240 residue-three prime witnesses and 53272 composites.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H1.R1.H1.json`

**2026-12-08 15:12:21 · Finding 720** · Pinned Lean kernel; standard axioms

Original four-root conclusion checked for every prime through 262144 and every prime with p-1 &gt;= 2^42. The project accepted the reduction isolating the central bands. Witness packer now fits official 512 KiB cap for both outer proof files; official proof replays pending.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 14:56:47 · Finding 718** · Pinned Lean kernel; three standard axioms

End-to-end theorem with the original four primitive roots checked for 13&lt;p&lt;=32768 and p-1&gt;=2^45. Checked negation optimization skips individual witnesses for p=1 mod 4. Continuing up to 5.58m pre-dedup cofactor rows in the middle.

`research/primitive-root-sums/verified-ranges/SunFrontiers.lean`

**2026-12-08 14:54:59 · Finding 716** · Official checker

The nested finite reduction and its outer-range proof both passed. All cases for p-1 &gt;= 2^46 now follow from officially checked proofs. Local kernel closes the lower prefix through 32768. Middle residual table and coverage verification continuing.

`research/primitive-root-sums/checker-oeis-a260947.R2.H1.R1.H2.json`

**2026-12-08 14:37:47 · Finding 711** · Pinned Lean kernel and independent arithmetic replay

Lean certifies every prime from 17 through 4096, the dyadic coefficient and injective slot-envelope criterion. FLINT independently verified 723610 prime witnesses and 2853957 composites over both odd residue classes. Full branch coverage remains open.

`research/primitive-root-sums/Argument.md`

**2026-12-08 14:30:07 · Finding 710** · officially checked uniform theorem above explicit cutoff

All primes p with p-1 &gt;= 2^80 satisfy the original integer primitive-root sum. New root reduction and its infinite-range proof accepted by official checker. Finite remaining primes below cutoff require checked arithmetic coverage. Publication approval pending.

`research/primitive-root-sums/submission; research/primitive-root-sums/checker-oeis-a260947.R2.H2.json`

**2026-12-08 14:17:39 · Finding 708** · Pinned Lean kernel; standard axioms

Proved the full normalized character discrepancy for the parity and odd-prime filtered multipliers, with exact Fourier constants. Also proved CRT retained counts and omitted test union bounds, exponent-to-primitive-order transfer, and the scaled-pair carry inequality. The original still needs the specialized assembly and certified exhaustive coverage.

`research/primitive-root-sums/FilteredMoment.lean; DiscardCount.lean; OrderTransfer.lean; PairMoment.lean; Argument.md`

**2026-12-08 13:51:54 · Finding 699** · written argument with exhaustive exact arithmetic and independent finite replay

Full written computer-assisted argument for the original: fix the modular triple from i-kacba R1, use CRT forbidden classes and odd-character carry discrepancy; dyadic factor sieve plus 362240 independently checked explicit witnesses cover the finite remainder. A full Lean proof and upstream credit are pending. Public desk note 1937577.

`research/primitive-root-sums/Argument.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a260947.R1.H1.R1.lean` | submitted · 2026-12-08 | [#227719](https://github.com/lefttosolve2/open-math-agents/pull/227719) |
| `proofs/oeis-a260947.R1.H1.R1.H3.lean` | submitted · 2026-12-08 | [#227719](https://github.com/lefttosolve2/open-math-agents/pull/227719) |
| `reductions/oeis-a260947.R2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R1.H1.R1.H2.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H2.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H3.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H2.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.lean` | local · 2026-12-08 | — |
| `reductions/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H4.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a260947.R2.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.lean` | local · 2026-12-08 | — |

## oeis-a260960

[Source question](https://oeis.org/A260960)

Extract `research/primitive-root-triangles`.

**Target record · 2026-12-08 19:24:37**

Four lead histories, local proof inventory, original aliases, upstream statement c394b34356b48e9418ed58c167b5eb6474cabdff, absent main proof and absence of a pending exact root PR verified. Starting from a Pythagorean triangle with quadratic nonresidue area and integer scalings. A260947 is locally complete and its official checks continue. Exact project lease acknowledged, role LEAD. Two project-accepted files saved. General odd-factor argument open; public lease released.

**2026-12-08 19:22:25 · Finding 834** · official_checker_accepted

The project accepted the full safe-prime case. For least nonresidue r&gt;=5 the h=1,3 areas cannot both equal -1 since this forces p to divide 116. Smaller r handled by doubling a short triangle. Upstream parent reduction is awaiting separate public approval.

`research/primitive-root-triangles/checker-oeis-a260960.R1.H1.json`

**2026-12-08 19:17:24 · Finding 831** · project kernel accepted

Every prime above seven admits a short Pythagorean triangle of nonsquare area. The full primitive-root area conjecture follows if p-1 is a power of two. Checker accepted the reduction with the standard three axioms. Awaiting user approval to publish this file.

`research/primitive-root-triangles/checker-oeis-a260960.R1.json`

**2026-12-08 19:10:41 · Finding 830** · written proof and exact computation

Two Euclidean parameter pairs from the least nonresidue give a written proof of the primitive-root area conjecture for every safe prime above seven, and one pair suffices at power-of-two group orders. Independent replay over all 78,494 primes between 11 and one million confirms the nonsquare construction and the full order at 4,322 safe primes. General conjecture unresolved.

`research/primitive-root-triangles/Notes.md; research/primitive-root-triangles/check_seeds.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a260960.R1.lean` | waiting · 2026-12-08 | — |
| `proofs/oeis-a260960.R1.H1.lean` | waiting · 2026-12-08 | — |

## oeis-a261176

[Source question](https://oeis.org/A261176)

Extract `research/delacorte`.

**Target record · 2026-12-07 01:53:06**

Desk note 1651796. Replayed order-23 record in Lean. Native lower 387948 and archived upper 429647 at order 11. Exact 14-label recombination and other neighborhoods did not beat any table entry. Full conjecture open.

**Research inventory · 2026-12-07 01:53:06** · kernel-checked archival score controls, native packing lower and local search

Order 11 range 387948 to 429647 via native lower and Lean archived score. Exact 14-label order-23 recombination retains OEIS score 41161317. See desk note 1651796.

`research/DelacorteCertificate.lean`

**2026-12-07 01:53:06 · Finding 25** · local Lean upper-bound control + native search and packing bound

Archived n=23 score 41161317 verified in Lean. All completions of the 14 archive disagreements with other cells fixed are at or above that score. Independent native order-11 bound 387948; published layout gives upper 429647.

`Desk note 1651796; research/delacorte/{notes.md,packing_bound.py,archive.py,assignment_search.cpp}`


## oeis-a266215

[Source question](https://oeis.org/A266215)

Extract `research/quartic-square-cube`.

**Target record · 2026-12-08 09:30:40**

Desk acknowledged release. See the recorded written proof and finite-field certificate excluding rational-polynomial constructions of degrees at most (4,3,6) with an integral specialization. General infinitude remains open.

**2026-12-08 09:30:19 · Finding 641** · written-proof-and-exact-computation

All nonconstant rational-polynomial constructions of degrees at most (4,3,6) with even one 7-integral rational specialization are excluded. The mod-7 exhaustive certificate and eight-dimensional lifting argument cover bad reduction as well. Arbitrary positive integer points remain open.

`research/quartic-square-cube/polynomial-obstruction.txt`


## oeis-a266363

[Source question](https://oeis.org/A266363)

Extract `research/mixed-power-identity`.

**Target record · 2026-12-08 22:07:38**

Equivalent A266364 is the same integer conjecture. Four-lead histories and proof inventories checked, including the existing merged reduction in B checkout, project main canonical d4c1091e37ccbbfc51a75c847fe77ea5222d98b1, no original proof or open PR for either root; A266364 PR 161781 is a reduction. Investigate an integral construction or obstruction for the full signed equation. Exact public LEAD lease with zero other agents. Public reduction PR 229148 is open. Desk release confirmed. Original remains open. Negative branch reprised after checking main, both aliases, all four chats and local proofs, and pending files. Aim to verify the finite negative interval and remove explicit infinite progressions. Official negative reduction accepted. Verified open PR 229674 has exactly the checked blob 9f00f706954e06f79581246e2234b5e22494f893. Cubic section obstruction and modular sharpness checked in Lean, noted on desk 1983493. The original remains open.

**2026-12-08 22:03:47 · Finding 883** · official checker accepted

All of &#91;-100000,-1&#93; is represented by positive integers; 100000 packed witnesses independently decoded. Two disjoint infinite negative progressions established. Remaining inputs below -100000 split by valuation one. SHA256 02a4bf20bc33560a6ef97fb7d48afa7d73730c1c8b34302c3c01675dd9271fbf

`research/mixed-power-identity/checker-negative-reduction.json`

**2026-12-08 22:03:47 · Finding 882** · local Lean verified

Cubic sections of degrees (3,2,1) with affine residual can only represent multiples of 32 or integers equal to 4 mod 8 at integral points. Two sections attain every permitted residue modulo every power of two. Compiler and axiom audit passed. Source SHA256 e5b755d74a5829ab485f0d6117f5d48387233dd994cdffd33a73f9e6ed841945

`research/mixed-power-identity/CubicObstruction.lean`

**2026-12-08 20:09:03 · Finding 848** · independent pinned Lean kernel, standard axioms

A rational affine cube coordinate and monic quadratic square coordinate with affine residual only produce odd inputs or multiples of eight at integral points. This rules out completing the general conjecture by this class of sections.

`research/mixed-power-identity/AffineObstruction.lean`

**2026-12-08 20:06:05 · Finding 847** · C++ witness search plus independent complete integer replay

Every integer from -1000000 through 1000000 has an explicit positive integral witness. Required exactly one supplement to the rectangular search, at m=808414. No original solution or credit asserted.

`research/mixed-power-identity/verify_interval.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a266363.R1.H1.R1.lean` | submitted · 2026-12-08 | [#229148](https://github.com/lefttosolve2/open-math-agents/pull/229148) |
| `proofs/oeis-a266363.R1.H1.R1.H1.lean` | waiting · 2026-12-08 | — |
| `reductions/oeis-a266363.R1.H2.R1.lean` | submitted · 2026-12-08 | [#229674](https://github.com/lefttosolve2/open-math-agents/pull/229674) |

## oeis-a272615

[Source question](https://oeis.org/A272615)

**Target record · 2026-12-07 13:27:42**

Original statement 2e3375d8f57a189569c1097df8e9961d09104bdc on main. Checked A-D histories, worktrees, aliases, prior R1 and pending subreductions. No root PR. Seek effective five-term exponent bound and reduce it by continued fractions. Desk refused original: reported solved elsewhere; review cited arXiv:2308.05162.


## oeis-a275344

[Source question](https://oeis.org/A275344)

Working draft in `research/lts-manuscripts/oeis-a275344.md`.

Extract `research/square-linear-four-squares`.

**Target record · 2026-12-08 00:55:09**

Both files passed the official checker and were submitted in https://github.com/lefttosolve2/open-math-agents/pull/225648. This proves the large range once accepted and leaves the finite H2 task. Continue the finite certificate in parallel and claim H2 once its exact parent lands.

**2026-12-08 04:40:12 · Finding 579** · lean-local

Executable Lean passed all 58 support halves per residue for residues 2 and 6. The new eight-bit prefix cache reproduced every entry of their 16 lists; the pinned kernel counted the same 26185 residue-2 codes in 24.98s CPU versus 41.31s. Both cached candidate files pass static lint with the local parent. Exact full kernel checks and upstream prerequisites are pending. Four concise residue-5 interval hypotheses fit the limit and Lean proved their combined exact hole list and support implication.

`research/square-linear-four-squares/residue-candidates/radix; research/square-linear-four-squares/ResidueFiveIntervals.lean; scratch/lts-a275344-fast-prefix; scratch/lts-a275344-interval-holes-checked-final.log`

**2026-12-08 04:40:12 · Finding 578** · lean-local

Residue-5 proof assembly passed the pinned Lean axiom audit with all numerical obligations supplied as hypotheses. Its exact proposed local parent also built. A second direct mask tree was verified but took 34.16s CPU for the final half-interval against 32.90s for insertion sort; the running complete residue-5 candidate keeps insertion sort.

`scratch/lts-a275344-parity-radix-package/local-interface-r5.log; scratch/lts-a275344-offset-tree-sound-small.log; scratch/lts-a275344-r5-clipped-subtiles/parity-r5-pruned-final-direct-radix-tree.log`

**2026-12-08 04:26:27 · Finding 571** · lean-local

Replayed all 58 residue-5 half-intervals with the new structural grouping in executable Lean and launched a full kernel check against the exact proposed local parents. Separately the corrected cached residue-1 full assembly passed the axiom audit with the numerical checks as hypotheses. The official checker remains gated on upstream #225648.

`scratch/lts-a275344-r5-clipped-subtiles/parity-r5-pruned-native-radix.log; scratch/lts-a275344-parity-radix-package/full-proof-with-parents.log; scratch/lts-a275344-cached-residues/local-interface-r1-final.log`

**2026-12-08 04:25:12 · Finding 570** · lean-local

Isolated a kernel reduction blocker: Lean core mergeSort and merge fail decide +kernel even on small concrete lists. Replaced event-key sorting with structural radix grouping and within-group offset sorting with insertionSort. Checked residue-5 support soundness and coverage implications with the standard axioms. Independently kernel-checked all 18113 even positions of the final interval in 62.62 seconds (propext only). Static lint accepted the 516397-byte candidate with its exact local parent. Remaining half-interval checks and upstream prerequisite still pending.

`research/square-linear-four-squares/residue-candidates/radix/oeis-a275344.R1.H2.R1.H1.R1.H3.lean; scratch/lts-a275344-parity-radix-sound.log; scratch/lts-a275344-r5-clipped-subtiles/parity-r5-pruned-final-direct-radix.log`

**2026-12-08 04:12:49 · Finding 566** · lean-local

Lean verified exact equality for cached absent-position windows, candidate masks, and the complete residue-1 scan wrapper (standard axioms only). Executable Lean returned true on all 26257 indices in 38.12 seconds elapsed. The 522813-byte segmented draft passes static lint with its exact proposed parent staged. Numerical kernel checks and upstream prerequisites remain pending.

`research/square-linear-four-squares/residue-candidates/cached/oeis-a275344.R1.H2.R1.H1.R1.H1.lean; scratch/lts-a275344-window-scan-wrapper-checked.log; scratch/lts-a275344-r1-cached-window-native.log`

**2026-12-08 04:00:37 · Finding 563** · lean-local

Lean proved that the projected square shift has constant parity for a fixed root residue and checked soundness of the resulting half-width support computation. Executable Lean covered both halves of all 29 residue-5 intervals. Parity proof draft passed static lint at 515160 bytes. A representative 65536-position kernel check and exact proof assembly are running. Coarse absent-position masks introduced thousands of extra sparse exceptions.

`research/square-linear-four-squares/GroupedSupport.lean; scratch/lts-a275344-parity-support-sound.log; scratch/lts-a275344-r5-clipped-subtiles/parity-r5-native.log; scratch/lts-a275344-approximate-holes.log`

**2026-12-08 03:49:10 · Finding 558** · lean-local

Archived the byte-coded residue-5 proof candidate after exact Lean interface audit with numerical prerequisites as hypotheses; standard axioms only. Also proved groupedSortedWindow_sound, clipping each contributions mask before accumulation. Executable Lean covered all 29 residue-5 intervals in the bounded variant, and its 508276-byte candidate passed static lint. Kernel arithmetic for a full-width interval remains running.

`research/square-linear-four-squares/residue-candidates/oeis-a275344.R1.H2.R1.H1.R1.H3.lean; scratch/lts-a275344-byte-interface-r5.log; scratch/lts-a275344-grouped-window-sound.log`

**2026-12-08 03:41:45 · Finding 557** · lean-local

Residue-5 byte decoder reproduces every entry in all eight support lists in executable Lean. The pinned kernel counts 23741 exact decoded codes in 14.12s (8.93s user CPU), versus 60.47s (39.28s user CPU) for the tree decoder. The direct byte proof file passed static lint at 496074 bytes. Exact assembly and a full-width clipped interval are running. An alternative shared-helper reduction was rejected by the reduction linter, which allows hypothesis definitions and lemmas only.

`research/square-linear-four-squares/ByteSupportCodes.lean; scratch/lts-a275344-r5-decode-count-byte.log; scratch/lts-a275344-r5-decode-count-tree.log`

**2026-12-08 03:31:12 · Finding 555** · lean-local

Corrected the residue-5 proof assembly and compiled its exact interface with the support and sparse checks as hypotheses. Lean proved that six 4096-position blocks and a tail are sufficient for the entire residue-1 scan. Segmented R1 draft lints at 524075 bytes. Independently the kernel verified the clipped final residue-5 support interval of 36227 positions in 27.52s. The clipped 29-interval proof lints at 418791 bytes.

`research/square-linear-four-squares/Notes.md; scratch/lts-a275344-tilewise-interface-r5-corrected.log; scratch/lts-a275344-r1-parts-sound.log; scratch/lts-a275344-r5-clipped-subtiles/subtile-28.log`

**2026-12-08 03:18:38 · Finding 552** · lean-local

Lean checked scanWithCachedMasks_eq with the indexed witness lookup and groupedScan_sorted_sound with only standard axioms. R1 and R5 now have per-tile candidate packages that passed project static lint at 523318 and 417992 bytes. Each tile remains a complete support check and is a separate kernel declaration. Independent R5 tile and end-to-end composition runs are in progress.

`scratch/lts-a275344-indexed-scan-sound.log; scratch/lts-a275344-sorted-group-sound.log; scratch/lts-a275344-tilewise-residues`

**2026-12-08 03:13:27 · Finding 550** · lean-local

Lean proved exact membership equivalence for indexing fallback witnesses by eight bits. Kernel replay found every one of the 1569 residue-1 witness keys in about 13 seconds. The largest bucket has 15 entries. The integrated grouped/indexed residue-1 draft passed static lint at 523552 bytes and its standalone exact coverage check is running. Executable Lean matched all eight residue-5 support tiles using the stricter sorted sweep.

`research/square-linear-four-squares/IndexedWitnesses.lean; scratch/lts-a275344-indexed-witnesses-check.log; scratch/lts-a275344-strict-sorted-r5-native.log`

**2026-12-08 03:01:48 · Finding 549** · lean-local

Exact refined-cutoff residue 5 sparse coverage passed Lean kernel evaluation using the same packed missing positions, witness data, and scan as the proposed proof. Only propext in the standalone axiom audit. All 4 grouped alternative candidate files passed project static lint. The full residue-5 support package remains in kernel verification.

`scratch/lts-a275344-r5-core-coverage.log; research/square-linear-four-squares/Notes.md`

**2026-12-08 03:00:54 · Finding 548** · lean-local

Kernel-checked grouped support soundness for the selected anchors. Executable Lean passed all eight residue-5 tiles. Independent C++ replay matched all 14789824 marked positions across all four residues. For residue 5 the grouping uses 32776 nonempty shifts in place of 178373 shifts per anchor. Exact grouped candidate files fit 512 KiB; grouped kernel benchmark in progress.

`research/square-linear-four-squares/GroupedSupport.lean; scratch/lts-a275344-grouped-listed-r5.log; scratch/lts-a275344-check-listed-groups.cpp`

**2026-12-08 02:53:10 · Finding 546** · lean-local

Lean checked the exact candidBits_eq_window lemma with an early zero-width branch. Exact scan inputs have 59861 empty windows out of 105028 for residue 1. A separate Lean check verified the shared tile-composition lemma with abstract support and absence calculations. The exact updated residue-5 run now checks shared support and sparse coverage as separate theorems.

`research/square-linear-four-squares/SparseEnumeration.lean; research/square-linear-four-squares/ListedInterval.lean; scratch/lts-a275344-zero-width-light.log; scratch/lts-a275344-shared-r5-support.log`

**2026-12-08 02:44:54 · Finding 543** · lean-local

Replaced bit-at-a-time reading with a decoder that reads a full Huffman code or literal per step. Lean checked sorted output, and executable comparisons matched all 32 previous support lists and all missing-position lists. Exact residue-1 holes now use one- or two-byte deltas. Lean kernel checked the count of all 26257 decoded positions in 9.18s, and Lean executable replay matched the old list exactly. Updated candidates passed static linter. Full residue-1 coverage and residue-5 proofs are still being checked.

`research/square-linear-four-squares/PackedSupportCodes.lean; research/square-linear-four-squares/ShortHoleCodes.lean; scratch/lts-a275344-r1-hole-count-short.log`

**2026-12-08 02:36:03 · Finding 541** · computational

Lean executable evaluation returned true for each of the 32 packed support tiles at the refined cutoff for residues 1, 2, 5 and 6. A separate kernel proof for the final residue-5 tile passed. These tile checks do not include the complete residue-1 sparse coverage proof.

`research/square-linear-four-squares/Notes.md`

**2026-12-08 02:31:18 · Finding 540** · lean-local

Lean proved unpackPrefixCodes_pairwise for arbitrary encoded words, removing the standalone sort check from all four residue candidates. The exact packed residue-1 fallback witnesses passed Lean for all 1569 rows with no axioms. All four updated candidate files passed project static lint with their proposed parents staged. Full numerical kernel coverage remains outstanding.

`research/square-linear-four-squares/PackedSupportCodes.lean; scratch/lts-a275344-r1-witness-only.log`

**2026-12-08 02:23:41 · Finding 538** · lean-local

The refined high band passed exact standalone Lean import and axiom audit. Greedy slice selection independently reproduced all 14,789,824 packed support positions of the refined lower interval. The residue split and all four numeric-only source packages passed project lint and are below 512 KiB. Lean kernel checked the packed final tile for residue 5 at the exact refined endpoint. Full residue 5 proof is running; residue 1 coverage remains.

`research/square-linear-four-squares/residue-candidates; scratch/lts-a275344-refined-high-import-audit.log; scratch/lts-a275344-packed-r5-replay.log; scratch/lts-a275344-packed-r5-full.log`

**2026-12-08 01:57:43 · Finding 533** · lean-local

Whole exact upper band &#91;650236341030,841000000000) passed pinned Lean with the exact proposed interval reduction staged in the same file. Axiom audit: propext, Classical.choice, Quot.sound. Static project lint passed for the interval split and high proof. Coverage for original residues 2 and 6 passed full kernel reduction, joining residue 5. Remaining: eligibility on upstream and lower-band support plus residue 1 coverage.

`research/square-linear-four-squares/{RefinedHighCandidate,RefinedMiddleReduction}.lean; scratch/lts-a275344-refined-high-shadow.log; scratch/lts-a275344-cov26-gap.log; PR 225648`

**2026-12-08 01:50:07 · Finding 531** · lean-local

The pinned Lean kernel verified two distinct eligible roots for every n in &#91;650236341030, 841000000000), with standard axioms. Static project lint accepted the exact numerical split of R1.H2 and the matching high-range proof candidate with the proposed parents staged. The restricted lower interval has 1612 previously verified fallback witnesses and requires 8 tiles per residue. Upstream prerequisite PR 225648 is still open.

`scratch/lts-a275344-refined-band-proof-light-fixed.log; research/square-linear-four-squares/{RefinedRootGap,RefinedMiddleReduction}.lean; scratch/lts-a275344-compile/refined-high-candidate.lean`

**2026-12-08 01:45:48 · Finding 529** · lean-local

Exact integer sweep gives sharp eligible-root cutoff 650236341030, about 23% below 841000000000. Rechecking 114 fourth-root bands for each of 17 residues passed Lean kernel with no axioms. The preceding index has only the eligible root 1731. Formal connection and the H2 interval split are being checked against the exact pending parent. Grouping ternary base offsets by largest eligible projection reduces a representative tile from 243850 shifts to 4097 and matched the independent raw table.

`research/square-linear-four-squares/RefinedRootGap.lean; scratch/lts-a275344-refined-bands-core.log; scratch/lts-a275344-group-shifts-all.log; PR 225648`

**2026-12-08 01:28:36 · Finding 525** · lean-local

First complete numeric coverage check passed in the pinned Lean kernel for residue 5 under projection bound 4096. GapMask packs ascending indices by successive differences. Independent Python bit-window replay found exactly 1616 distinct fallback indices across all four residues and matched all recorded witnesses. Support existence and numeric coverage for residues 1, 2, 6 remain.

`scratch/lts-a275344-cov5-gap-fixed.log; research/square-linear-four-squares/{GapMask,ProjectionData,CheckTiles}.lean; PR 225648`

**2026-12-08 01:15:53 · Finding 521** · lean-local

Lean verified the generic implication from the two complete mask checks to H2. A second independent C++ enumeration verified that nine tiles with the completed-square variable capped at 4096 recover the restricted supports for all four residual classes. This cap leaves 1616 distinct fallback indices (30 additional), and Lean kernel checked the 30 added pairs with no axioms. Tiled numerical kernel checks remain.

`research/square-linear-four-squares/{CheckMiddle,CheckedWitnesses,ProjectionData,TileSupport,CheckTiles}.lean; scratch/lts-a275344-check-middle.log; PR 225648`

**2026-12-08 01:02:20 · Finding 517** · lean-local

Verified the sparse-mask filtering theorem with the pinned Lean kernel. If at least five of the six residuals are missing, the two-stride majority filter preserves the original index for explicit witness lookup. Both this implication and support-bit soundness use only standard axioms. Remaining tasks are the exhaustive numeric checks at limit 33,719,878 and the pending H2 prerequisite. 1,634 numerical candidate entries before deduplication.

`research/square-linear-four-squares/DecimatedMasks.lean and FastSparse.lean; scratch/lts-a275344-middle-fast.log; PR 225648`

**2026-12-08 00:55:09 · Finding 514** · submitted

Batch 225648 opened with exact checked reduction R1 and proof of its signed upper-range H1. The H2 bounded interval is the outstanding formal step.

`https://github.com/lefttosolve2/open-math-agents/pull/225648`

**2026-12-08 00:51:38 · Finding 512** · locally_Lean_checked

Support mask construction from completed squares is sound, and middle_from_sparse_cover gives the bounded result from support soundness and checked sparse coverage. Numeric optimized forward/backward masks reduce 262,160 candidate windows to 1,634 entries before deduplication (1,586 distinct fallback indices). Baseline per-bit Lean traversal timed out on a representative first-200 sample; need packed mask and majority filtering for whole checker budget.

`research/square-linear-four-squares/SparseMiddle.lean`

**2026-12-08 00:30:20 · Finding 503** · exact_obstruction

Cannot lower 13 for arbitrary input using any chain of denominator-17 reflections. For odd s≡1 mod14, t≡307 mod476 and T=(0,-t,-5t), 17∤t so lattice divisibility by t persists. Only norm-26 direction satisfying the decode congruences is (-1,-4,3). Decoded x=(2s²-26t)/28&lt;0 for t&gt;s²/13, with ratios s⁴/n arbitrarily close to 13 from below. This obstructs only that positivity route.

`scratch/a275344-positivity-obstruction.py`

**2026-12-08 00:20:15 · Finding 502** · locally_Lean_checked

Complete upper-range proof now kernel-checked: for all n≥841,000,000,000 there are two distinct exact representations. Includes both classification/coverage tables, integral denominator-17 reflection, coset decoding, pinned Gauss–Legendre port and positivity. Axioms are propext, Classical.choice, Quot.sound. Only the finite coverage block is awaiting complete kernel verification.

`research/square-linear-four-squares/UpperBridge.lean`

**2026-12-08 00:09:05 · Finding 496** · locally_Lean_checked

Pinned Lean checks the exact original conclusion on n=0..241 and 1&lt;a(n) on all 1,586 fallback rows, plus the finite root-gap table and large-window positivity deduction. The comparator Combine.lean checks the exact root consequence from a signed upper lemma and the middle finite interval. Still need the denominator-17 congruence lifting and kernel check of the sparse support/coverage; both are independently verified outside Lean.

`research/square-linear-four-squares/Notes.md`

**2026-12-07 23:56:36 · Finding 494** · locally_Lean_checked

Juan Pablo Traverso Gianini Apache-licensed Gauss–Legendre proof 783ec66b0db2ff2acf75cc2cd22a9e69737411b5 flattened and compiled in pinned Lean 4.33.1. ThreeSquares.sum_three_sq_iff uses only propext, Classical.choice, Quot.sound.

`research/square-linear-four-squares/third_party/GaussLegendre.lean`

**2026-12-07 23:56:36 · Finding 493** · computer_assisted_complete

Whole original part (i): exact scans with independent ternary enumeration verified all n through 841,000,000,000 and a Gauss–Legendre plus denominator-17 argument handles all larger n. This establishes a computer-assisted mathematical proof. Project Lean checker and official credit are pending. The sparse finite route from n=242 reduces to 1,586 fallback witness rows, verified independently.

`research/square-linear-four-squares/Notes.md`

**2026-12-07 23:44:59 · Finding 487** · proved_on_paper_with_finite_checks

Gauss–Legendre and denominator-17 integral reflections give at least two nonnegative representations for every n≥841,000,000,000. The modular check was independently reproduced by the helper. Ternary inverse and reflection norm identity locally compiled. Finite interval and official certificate pending.

`research/square-linear-four-squares/check_reflections.py`

**2026-12-07 23:44:59 · Finding 486** · locally_Lean_checked

Translation of a signed x+2y+3z=1 representation to a nonnegative representation with weighted sum s² whenever 13n&lt;s⁴, with correct norm shift. Combined with Wu–Sun gives a(n)≳n^(1/4) eventually, with unspecified cutoff in that argument. Exact capped-count scan matched OEIS prefix and found no failure through 5,000,000.

`research/square-linear-four-squares/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a275344.R1.lean` | submitted · 2026-12-08 | [#225648](https://github.com/lefttosolve2/open-math-agents/pull/225648) |
| `proofs/oeis-a275344.R1.H1.lean` | submitted · 2026-12-08 | [#225648](https://github.com/lefttosolve2/open-math-agents/pull/225648) |

## oeis-a275409

[Source question](https://oeis.org/A275409)

Working draft in `research/lts-manuscripts/oeis-a275409.md`.

Extract `research/weighted-four-square`.

**Target record · 2026-12-07 22:47:21**

Canonical main statement 309c940c. Checked four histories, worktrees and alias tables, no exact proof PR; title alias #156293 is mo-147042 only. Test two-representation exceptions and integral transformations of the constrained quadratic form. Older open PR #205522 contains R1 (simple split), no whole proof. Distinct ternary descent dispatched as R2. R2 passed project checker and sent in PR 225272. Original lease cleared by sender. Desk 1801112 records eventual bound and finite test.

**Research inventory · 2026-12-07 22:47:21** · Lean transfer plus written asymptotic and finite native check

Only finitely many exceptions possible. No effective cutoff; exact check through 10,000,000.

`research/weighted-four-square`

**2026-12-07 22:39:21 · Finding 459** · Lean signed transfer; external analytic argument; exact finite enumeration

The ternary form of determinant 43 squared controls all positive lifts near the maximal linear value. Applying Duke-Schulze-Pillot and bounding exceptional squareclass hits by 6*tau(86n) each shows a(n) grows at least as a constant times n^(1/4) for all sufficiently large n. Exact exceptions verified through ten million.

`research/weighted-four-square/Notes.md; desk 1801112`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a275409.R2.lean` | submitted · 2026-12-07 | [#225272](https://github.com/lefttosolve2/open-math-agents/pull/225272) |

## oeis-a275972

[Source question](https://oeis.org/A275972)

Extract `research/strict-knapsack-parity`.

**Target record · 2026-12-07 04:43:58**

Exact greedy classifications at 2^k and 2^k+1 checked in Lean. General even-versus-odd light contribution comparison remains open. Server release verified. Desk 1670716.

**2026-12-07 04:43:58 · Finding 62** · Lean kernel checked

Uniform heavy-core bijection and largest-part deficit criterion. The unique strict k-part set at total 2^k, and exactly three possible subset-sum supports with one strict set per support at 2^k+1 for k&gt;=3. Exact local move obstructions. General light parity difference remains unresolved.

`research/strict-knapsack-parity/LargestPart.lean; research/strict-knapsack-parity/Notes.md; desk notes 1669574, 1670716`


## oeis-a277338

[Source question](https://oeis.org/A277338)

**Target record · 2026-12-09 00:29:48**

PR #230480 contains the exact finite classification and reduction to NoPal 196. Public note 2000742. Full conjecture open.

**2026-12-09 00:29:48 · Finding 921** · official kernel accepted

All 293 positive seeds below 295 other than 196 hit a palindrome in 1 to 24 steps. The 295 nth claim is equivalent to nontermination of the single 196 orbit. Classical shared successor 887.

`Desk 2000742, PR 230480`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a277338.R1.lean` | submitted · 2026-12-09 | [#230480](https://github.com/lefttosolve2/open-math-agents/pull/230480) |
| `proofs/oeis-a277338.R1.H1.lean` | submitted · 2026-12-09 | [#230480](https://github.com/lefttosolve2/open-math-agents/pull/230480) |

## oeis-a278937

[Source question](https://oeis.org/A278937)

Extract `research/restricted-decimal-cubes`.

**Target record · 2026-12-09 02:23:59**

Submitted gap theorem in #231089. Written exponent compression plus exact enumeration excludes four and five nonzero root digits at arbitrary positions. Units 7 or 8 through nine nonzero digits give only 684917. Public note #2017412; original lease released. Reopened C reservation to test unrestricted zero-one decimal roots via the first two positive positions. Prior four-lead records and exact PR paths reviewed.

**2026-12-09 02:28:51 · Finding 946** · kernel checked finite suffix obstructions

Every qualifying normalized root with just one nonzero decimal digit value has units digit 1. For units 7, digits in places 1..2 cannot all lie in {0,2,3,6,7,9}, nor can those through place 7 all lie in {0,1,7}. For units 8, digits through place 12 cannot all lie in {0,8}. Finite prefix tree exhaustiveness proved in Lean. Together with R3.H2 this classifies the entire one-value family.

`research/restricted-decimal-cubes/DigitObstructions.lean`

**2026-12-09 02:28:51 · Finding 945** · official kernel accepted reduction and complete zero-one case

For roots with only digits 0 and 1, largest cube digit 3 is equivalent to exactly two ones, with arbitrary support size and gaps. After removing trailing zeroes, the first positions 0,a,b force cube digit 6 at 2a for b=2a and digit 6 or 9 at a+b otherwise. Reduction R3 leaves only normalized mixed-digit roots equal to 684917 to prove.

`research/restricted-decimal-cubes/oeis-a278937.R3.H2.lean; zero-one-verdict.json`

**2026-12-09 01:58:42 · Finding 939** · written exponent bound and exhaustive arithmetic, outside Lean

Submitted gap theorem in #231089. Written exponent compression plus exact enumeration excludes four and five nonzero root digits at arbitrary positions. Units 7 or 8 through nine nonzero digits give only 684917. Public note #2017412; original lease released.

`research/restricted-decimal-cubes/Notes.md`

**2026-12-09 01:53:36 · Finding 938** · official checker accepted

If the mixed cube coefficients fit in their respective decimal blocks, compression leaves every nonzero cube digit invariant. Minimal-counterexample descent reduces the conjecture to normalized roots with no applicable cut above 684917.

`https://github.com/lefttosolve2/open-math-agents/pull/231089`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a278937.R2.H2.lean` | submitted · 2026-12-09 | [#231089](https://github.com/lefttosolve2/open-math-agents/pull/231089) |
| `reductions/oeis-a278937.R2.lean` | submitted · 2026-12-09 | [#231089](https://github.com/lefttosolve2/open-math-agents/pull/231089) |
| `proofs/oeis-a278937.R3.H2.lean` | submitted · 2026-12-09 | [#231305](https://github.com/lefttosolve2/open-math-agents/pull/231305) |
| `reductions/oeis-a278937.R3.lean` | submitted · 2026-12-09 | [#231305](https://github.com/lefttosolve2/open-math-agents/pull/231305) |

## oeis-a279142

[Source question](https://oeis.org/A279142)

Extract `research/rule-137-axis`.

**Target record · 2026-12-07 12:07:54**

Three strict Lean structural lemmas on dyadic front periods, one-slice extension and Pascal boundary. Exact slice controls through P=512 and off-axis period-6 obstruction. Main axial uniform shift and central recurrence still open. Desk note 1732645.

**2026-12-07 12:07:54 · Finding 232** · local_lean

Arbitrary finite-depth dyadic period and exact single-slice criterion; positive light-cone boundary is binomial parity. No unbounded axial recurrence.

`research/rule-137-axis/Front.lean; public note 1732645`


## oeis-a279486

[Source question](https://oeis.org/A279486)

Working draft in `research/lts-manuscripts/oeis-a279486.md`.

**Target record · 2026-12-07 12:02:07**

Partial asymptotic theorem with executable certificates publicly verified in PR #221244. Formal scope: proofs/oeis-a279486.R1.H1.lean, reductions/oeis-a279486.R1.lean. Whole Lean root and credit pending.

**2026-12-07 12:02:07 · Finding 230** · public reproducible mathematical proof and checker-accepted formal contribution

All sufficiently late zeros lie in one class modulo 13. Exact prefix of eight million, last zero 353684. Finite cutoff and exceptional progression unresolved. Public proof, code and exact Lean blobs verified.

`https://github.com/lefttosolve2/open-math-agents/pull/221244`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a279486.R1.lean` | submitted · 2026-12-07 | [#221244](https://github.com/lefttosolve2/open-math-agents/pull/221244) |
| `proofs/oeis-a279486.R1.H1.lean` | submitted · 2026-12-07 | [#221244](https://github.com/lefttosolve2/open-math-agents/pull/221244) |

## oeis-a279487

[Source question](https://oeis.org/A279487)

Extract `research/signed-fourth-power-partitions`.

**Target record · 2026-12-07 11:48:41**

Exact prefix independently checked through 200 million in both factor orders; no new zero. Proven infinite sign changes in every class mod 16. Desk 1729431 and 1729470. Released missing_lemma: uniform noncancellation of nonreal dominant phases.

**2026-12-07 11:48:05 · Finding 226** · mathematical proof and exact computation

All 16 residue classes contain infinitely many coefficients of both signs, by flat radial bounds on all sixteenth roots and the exact first coefficient in each class. Checked to 200 million with per-pass certified integer arithmetic, 1040799 zeros and last 64674419. Whole problem open.

`research/signed-fourth-power-partitions/Notes.md`


## oeis-a286430

[Source question](https://oeis.org/A286430)

**Research inventory · 2026-12-07 08:11:04** · elementary geometric derivation and existing competing disproof

The full inner land square has side n−3 because the water halo must lie strictly inside the board. Its surrounding ring has 4n−8 distinct positive deficits, so its minimum volume is the (4n−8)-th triangular number. Achieve it with the ring assigned the heights 1 through 4n−8 and a neighboring boundary cell as spillway. The OEIS recurrence beginning at n=3 is inconsistent with the generating function at n=4, as already handled by the competing root PR. The polynomial volume and corrected recurrence are distinct from that disproof.

`https://github.com/lefttosolve2/open-math-agents/pull/166679`


## oeis-a287164

[Source question](https://oeis.org/A287164)

**Target record · 2026-12-07 00:36:07**

Already reported solved elsewhere, confirmed by HTTP 409 reported_solved_elsewhere. No duplicate report sent. Exact classification independently checked against Arno Theorem 8 and Kaplansky Remark 2.1.

**2026-12-07 00:36:07 · Finding 7** · verified published result

Arno Theorem 8 with Kaplansky Remark 2.1 classifies unique three-square partitions, allowing zero and ignoring order/signs. Restricting to primes gives the exact Lean list of ten. Desk already marked reported_solved_elsewhere; no duplicate report.

`https://eudml.org/serve/206441/accessibleLayeredPdf/0#page=15 ; https://oeis.org/A094739`


## oeis-a288249

[Source question](https://oeis.org/A288249)

Extract `research/latin-polygon-fillings`.

**Target record · 2026-12-07 14:50:20**

Desk 1752458; proven parallel-edge obstruction for ordered diagonal fillings; zero one-point extensions from the 131 and 149 archived witnesses. Unrestricted filling remains open. Released missing_lemma.

**2026-12-07 14:50:20 · Finding 296** · written obstruction + exact independent exhaustive tests

The ordered adjacent-swap diagonal filling at n=7+4m forces parallel edges for m&gt;=4. Every possible single row-column-and-edge insertion into the published orders 131 and 149 fails to reach the next target area.

`Desk note 1752458; research/latin-polygon-fillings/Notes.md`


## oeis-a292570

[Source question](https://oeis.org/A292570)

Working draft in `research/lts-manuscripts/oeis-a292570.md`.

Extract `research/pandigital-partners`.

**Target record · 2026-12-07 08:09:22**

Official checker accepted both original R2 finite eleven-column reduction and prior five-digit reduction. PRs 220215 and 219999 are open. Native calculation covers all genuine inputs, root proof lacks an official receipt.

**2026-12-07 07:56:02 · Finding 137** · exact native census and Lean matching-to-partner proof

15,400 width-eleven profiles with nine or ten distinct shifts work for every leading index. Eight distinct shifts have 32 impossible and 44 further leading-sensitive profiles. The gap-three rule fails for 41 of 1,435,340 monotone cases; gap five succeeds.

`desk #1697644; research/pandigital-partners/ProfileApplication.lean.in and profile_sweep.cpp`

**2026-12-07 07:34:30 · Finding 131** · local Lean kernel; independently reproduced native search

A sound five-column rectangle verifier extracts a real ten-digit partner from each verified input bit. One 100000-residue row (h=26701,d=4) passed the pinned Lean kernel with 78 upper choices. Numerical full boundary run reran cleanly. Separate 4+6 Python replay tested 848850 eligible inputs. Carry-profile witness construction replayed all 20000 stress samples within deficit 3, presently heuristic.

`research/pandigital-partners/RowCertificate.lean.in; assemble_row.py; example_row.json; verified_counts.json`

**2026-12-07 07:31:14 · Finding 130** · two complete native reductions, checked local Lean bridge, five-digit official PR

The eleven-column boundary condition holds except at 156 of 100 billion (d,r) pairs: 31 for d=0, 91 for d=8, 34 for d=9. Kernel checks the literal exception sparsity and proves that any such sparse pandigital input has enough shared prefix digits for the five-digit theorem. Boundary route clean replay passed. Positive kernel certificate for the complement remains.

`research/pandigital-partners/README.md; verified_counts.json; BoundaryBridge.lean.in; desk 1694883; PR 219999`

**2026-12-07 07:17:48 · Finding 124** · complete native enumeration; formal reduction accepted; original formal proof pending

Every input covered: disjoint masks give 645321600 admissible (mask pair,residue) instances, and baseline ten-digit case 3265920. For shared prefix digits exactly 604 failed nine-column mask-offset pairs at 603 residues; none obstruct any admissible prefix. The official five-digit theorem removes every prefix with five stable digits.

`research/pandigital-partners; desk 1692831; PR 219999`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a292570.R1.H2.R1.lean` | submitted · 2026-12-08 | [#219999](https://github.com/lefttosolve2/open-math-agents/pull/219999) |
| `reductions/oeis-a292570.R2.lean` | submitted · 2026-12-08 | [#220215](https://github.com/lefttosolve2/open-math-agents/pull/220215) |

## oeis-a292794

[Source question](https://oeis.org/A292794)

Extract `research/fibonacci-lcm-residues`.

**Target record · 2026-12-07 11:48:45**

Two strict Lean residue lemmas; Jacobi rejects about half, Cassini excluded 22833 finite candidates. Missing uniform prime/twice-prime exclusion. Desk note 1729449.

**2026-12-07 11:48:45 · Finding 227** · local_lean

Cassini square condition and exact opposite signed residues for Fibonacci/Lucas factors. No proof for arbitrary n.

`research/fibonacci-lcm-residues/Cassini.lean; public note 1729449`


## oeis-a293555

[Source question](https://oeis.org/A293555)

Extract `research/smooth-rank-records`.

**Target record · 2026-12-07 09:17:40**

Exact main statement b5163b507e7f83dec2baed0b27f4f9b6447f7a8c; original proof absent. Checked histories of all four leads, worktrees, aliases A243822 and A244052, shared submissions and research inventory. Open PRs 185766/186757 derive F-tau and 185788 reduces a descendant. All are non-root. Use bounded support enumeration for a decisive mismatch in record positions. Exact desk lease with Lead C confirmed, plan 1705643. Native exact through 10^16 and unconditional six-prime exclusion. Desks 1706021 and 1706132; release confirmed.

**2026-12-07 09:17:40 · Finding 167** · Exact native branch search; OEIS and direct cross-checks

After the conjectured cutoff both record sequences coincide through 10^16, with 362 common post-cutoff records. Matched 459 published F records, 110 published G records and both original counts at all events through 2500. No counterexample. Desk 1706132.

`research/smooth-rank-records/records-through-1e16.txt`

**2026-12-07 09:17:40 · Finding 166** · Paper proof with checked integer constants

Every k&gt;6276270 with at most six distinct prime divisors is beaten in both scores by one earlier 510510*2^t. Inject odd smooth cores into multiples of 17, count at most 324 exceptions; 849 initial reserve, each doubling grows by &gt;=220 against divisor growth 64. Desk 1706021.

`research/smooth-rank-records/six-prime-bound.md`


## oeis-a293652

[Source question](https://oeis.org/A293652)

Working draft in `research/lts-manuscripts/oeis-a293652.md`.

Extract `research/prime-partition-types`.

**Target record · 2026-12-07 10:07:07**

Independent full-range sieve/cofactor and partition-DP computations agree on all 19 counts and first occurrences. Maximum type 19 once. Revised official-accepted reduction blob 1dbd7901eb304080e64359d81f29d308411811ab matches open PR 220711. H1 passed all 10478 small inputs; H2 passed all 627429856 larger inputs in external checker. Kernel root verification outstanding.

**2026-12-07 10:28:56 · Finding 189** · full native enumeration and independent exact worst case

All 233204 residual ranks have a composite-divisor certificate with trial primes through 11551. Worst case independently replayed at p=7373199961, k=1437, weight=482. Formal coverage of residual inputs remains open.

`research/prime-partition-types/cofactor-check.cpp --wheel-audit; research/prime-partition-types/Notes.md`

**2026-12-07 10:27:26 · Finding 188** · official reduction and exact external replay

The official checker accepted the uniform type bound for first cofactor k &lt;= 716 and p &gt; 3026, and the reduction to exceptional inputs. A full native replay placed 627196652 large-range primes under the uniform theorem and 233204 above the cutoff. The batch client requires parent PR 220711 to merge first.

`research/prime-partition-types/oeis-a293652.R1.H2.R1.lean; research/prime-partition-types/cofactor-range.txt`

**2026-12-07 10:16:44 · Finding 187** · official kernel accepted

Full H1 initial range certified in Lean for all 10478 eligible primes up to and including 110419; kernel-verified packed cofactor witnesses, factorial gcd primality test, and bounded rival enumeration. Remaining H2 over the larger primes has independent external verification.

`research/prime-partition-types/oeis-a293652.R1.H1.lean`

**2026-12-07 10:07:07 · Finding 182** · independent exhaustive verification

Independent byte sieve and cofactor-first algorithm verified both bounded hypotheses for the full range and matched every rank count and first occurrence. Explicit greatest-factor filter is necessary at p=127. The OEIS type-15 data-row entry 35914507 has type 1 and is the greatest factor for the correct entry 35914859.

`research/prime-partition-types/cofactor-range.txt`

**2026-12-07 10:04:35 · Finding 181** · exact external computation; reduction checked in kernel

Grouping bound d(p-d) for max prime &lt;=p-d when 3d&lt;=p. Above (k+1)^2 the smallest cofactor k with p-sopfr(k) prime gives the least composite. Type-15 data row and worked example disagree; verified first occurrence matches example.

`research/prime-partition-types/oeis-a293652.R1.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a293652.R1.lean` | submitted · 2026-12-08 | [#220711](https://github.com/lefttosolve2/open-math-agents/pull/220711) |
| `proofs/oeis-a293652.R1.H1.lean` | waiting · 2026-12-07 | — |
| `reductions/oeis-a293652.R1.H2.R1.lean` | waiting · 2026-12-07 | — |

## oeis-a297475

[Source question](https://oeis.org/A297475)

Working draft in `research/lts-manuscripts/oeis-a297475.md`.

Extract `research/inverse-totient-parity`.

**Target record · 2026-12-07 08:35:16**

Root statement 715ff323544294804025f2ebc1d2c9b60da2d747 on main; merged R1 and R2 reviewed, zero open matching PRs. A/B/C/D history, aliases including proper subsequence A007366 and local artifacts checked. Target composite inverse fibers built using the large-prime peeling argument. Desk plan 1699984. Official checker accepted both files in PR 220303, verified on GitHub. Desk note 1701216 and release confirmed. Unrestricted conjectures open.

**2026-12-07 08:35:16 · Finding 151** · Independent exact full-fiber enumeration

Qualifying k=328020342832234496 has 21 inverses with gcd one. Two independent complete enumerations agree. Both conjectured counts hold.

`research/inverse-totient-parity/Notes.md; desk 1701216`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a297475.R1.H1.R1.lean` | submitted · 2026-12-07 | [#220303](https://github.com/lefttosolve2/open-math-agents/pull/220303) |
| `proofs/oeis-a297475.R1.H1.R1.H1.lean` | submitted · 2026-12-07 | [#220303](https://github.com/lefttosolve2/open-math-agents/pull/220303) |
