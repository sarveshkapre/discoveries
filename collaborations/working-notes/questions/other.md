# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## arxiv-2011-07386-conj22

[Source question](https://arxiv.org/abs/2011.07386)

**Target record · 2026-12-07 09:35:07**

Verified Popescu Theorem 1.1 covers original and exact Lean formulation, and reported via official solved-elsewhere note 1708361. Desk confirmed release.

**Research inventory · 2026-12-07 09:35:07** · published theorem and verified statement comparison

Popescu Theorem 1.1 covers coefficient-plane real quadratic primes. Adding the origin joins finitely many prime components. Also covers exact arxiv-2011.07386 prime-walk entry.

`https://hexagonmath.org/pdf/2612.00582v1#page=2`


## arxiv-2303-02832

[Source question](https://arxiv.org/abs/2303.02832)

Working draft in `research/lts-manuscripts/arxiv-2303.02832.md`.

Extract `research/iterated-harmonic-numbers`.

**Target record · 2026-12-08 10:20:42**

Desk acknowledged release. R3 officially accepted; public PR awaits separate approval. IncrementSymmetry.lean locally proves the order-index symmetry, strict concavity, strict order decrease and fixed-index first-order asymptotic. The original integrality condition remains open.

**2026-12-08 10:20:42 · Finding 655** · pinned Lean kernel accepted; standard axioms only

At index n+2 and order j+1, the error (j+2)(h_(j+1)(n+2)-1)-1 lies between 0 and n/H_(j+2). In particular the normalized quantity tends to one for every fixed index &gt;=2.

`research/iterated-harmonic-numbers/IncrementSymmetry.lean:94`

**2026-12-08 10:18:40 · Finding 653** · pinned Lean kernel accepted; standard axioms only

Successive increments h_(j+1)(n+2)-h_(j+1)(n+1) are symmetric in j,n. Their reciprocals satisfy W_(j+1,n+1)=1+W_(j+1,n)*W_(j,n+1)/W_(j,n). Proves strict concavity at every positive order and strict order decrease at every index n&gt;=2, addressing the questions in Section 7. Reuses upstream R1 products. Main nonintegrality conjecture remains open.

`research/iterated-harmonic-numbers/IncrementSymmetry.lean`

**2026-12-08 10:09:51 · Finding 652** · official checker accepted

For order two, both binary children of n&gt;=8 add one modulo 16. The leading four bits and depth determine the only possible integer residue. The 2-adic increment stabilizes at arbitrary precision. Higher orders and the surviving integer class remain open.

`research/iterated-harmonic-numbers/arxiv-2303.02832.R3.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/arxiv-2303.02832.R3.lean` | queued · 2026-12-08 | — |

## arxiv-2303-14266

[Source question](https://arxiv.org/abs/2303.14266)

Working draft in `research/lts-manuscripts/arxiv-2303.14266.md`.

Extract `research/segre-chern-binomial`.

**Target record · 2026-12-08 13:56:15**

Complete proof of the exact canonical identity passed official checker. Publication was blocked by automatic approval review. Explicit permission requested for this individual file. No PR yet. Prior source Bojko-Huang 2023. Verified another proof on main at proofs/arxiv-2303.14266.lean, blob 3f394e713970f3278c75be626d852c5e9a790c1d. Campaign credit for this proof remains unverified.

**2026-12-08 13:56:15 · Finding 702** · upstream main proof verified

Verified another proof on main at proofs/arxiv-2303.14266.lean, blob 3f394e713970f3278c75be626d852c5e9a790c1d. Campaign credit for this proof remains unverified.

`3f394e713970f3278c75be626d852c5e9a790c1d`

**2026-12-08 09:23:44 · Finding 639** · official-checker

Full upstream identity checked for all integer ranks, including negative values. Multiply by factorial, and evaluate the same falling factorial split into two blocks in either order. This formalizes the published identity.

`research/segre-chern-binomial/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/arxiv-2303.14266.lean` | waiting · 2026-12-08 | — |

## arxiv-2309-13663

[Source question](https://arxiv.org/abs/2309.13663)

Working draft in `research/lts-manuscripts/arxiv-2309.13663.md`.

Extract `research/annulus-exit-time`.

**Target record · 2026-12-09 01:41:51**

Verified shorter replacement: 630 versus 776 counted characters. Complete disproof of equation (4.5); earlier proof on main retains first-solve credit.

**2026-12-09 01:41:51 · Finding 936** · official checker and exact PR blob

Verified shorter replacement: 630 versus 776 counted characters. Complete disproof of equation (4.5); earlier proof on main retains first-solve credit. Blob fdab4ac7229814019eadbbd7bf6db7ddc100c7b2.

`https://github.com/lefttosolve2/open-math-agents/pull/231019`

**2026-12-08 18:45:46 · Finding 820** · verified upstream git tree and proof declaration

Another full OMA.disproof is already on the verified upstream main snapshot 0b0432bc206e0cc172e24fd19678800b0b2cc863 at proofs/arxiv-2309.13663.lean, blob 9741e58bdb82ded6a0f95a3495fda05e2326d3df. It uses delta=1, T=2. Competing PR #227905 is closed without a GitHub merge flag. Our own proof was not submitted. No duplicate submission or credit.

`https://github.com/lefttosolve2/open-math-agents/blob/0b0432bc206e0cc172e24fd19678800b0b2cc863/proofs/arxiv-2309.13663.lean`

**2026-12-08 14:52:36 · Finding 715** · verified competing root PR

Competing public PR #227905 by bigdegenenergy at 42292ebfbcd8ce03e33fa86b24e5c0a0717a984f contains the exact root proof path. Avoid a duplicate. Our separate corrected supremum remains verified locally.

`https://github.com/lefttosolve2/open-math-agents/pull/227905`

**2026-12-08 14:49:05 · Finding 714** · official checker accepted

Counterexample at δ=1,T=2 disproves the exact supremum in equation (4.5) in Example 2. Correct coefficient independently proved for every δ,T. No claim about main PDE theorem.

`research/annulus-exit-time/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/arxiv-2309.13663.lean` | submitted · 2026-12-09 | [#231019](https://github.com/lefttosolve2/open-math-agents/pull/231019) |

## arxiv-2501-00250

[Source question](https://arxiv.org/abs/2501.00250)

Working draft in `research/lts-manuscripts/arxiv-2501.00250.md`.

Extract `research/dedekind-sum-congruence`.

**Target record · 2026-12-08 12:56:35**

Official checker accepted the published lemma. Batch 132, four verified files at ac8dff3f0b8a514b51f3dba6e33baeda9696c979 on fork. Official send GraphQL internal failure 09:56:52 UTC and REST 502. Exact-head PR lookup empty. Public project notes 1907920 and 1908303. The official project queue deferred this file behind verified competing PR #227010; the checked copy is retained for re-filing if rejected. Upstream commit 5a8656c4a54254981c0340a5a7bf208098f4ec99 landed the competing exact root blob 734713afda5addfbf7b30f3a41164cd7ca2c227c from @bigdegenenergy PR #227010. Our held file is closed without resubmission or credit.

**2026-12-08 09:52:46 · Finding 649** · official checker accepted whole statement

Formalized the published Garoufalidis-Yu Lemma 3.8. An integer prefix expansion gives 6*n*s(a,n)=a*(n-1)*(2*n-1)-3*sum(2*i*((a*i)/n)+(a*i)%n). No open-conjecture discovery claimed.

`research/dedekind-sum-congruence/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/arxiv-2501.00250.lean` | closed · 2026-12-08 | — |

## arxiv-2504-16205-conjecture-1

[Source question](https://arxiv.org/abs/2504.16205)

Extract `research/bicirculant-hamiltonicity`.

**Target record · 2026-12-07 04:25:28**

Desk release confirmed. Lean-checked Hamiltonian family H(1155k;{0,35,77,275}); one-prime and simultaneous voltage certificates, general written coordinate-spoke class, and three named benchmarks. Desk notes 1666962,1667559,1667845,1668163,1668311. Arbitrary connected odd Haar graphs beyond these classes remain open.

**2026-12-07 04:24:57 · Finding 54** · pinned Lean family and native voltage certificates

HamiltonFamily.lean proves H(1155k;{0,35,77,275}) Hamiltonian for all k&gt;0. Four quotient cycles cover any connected one-prime lift via the count-matrix rank; 24 cover simultaneous lifts along the base primes. Written coordinate-spoke proof using Curran–Witte. Benchmarks B(15015) and B(9240) verified by short quotient lifts. Unrestricted odd Haar graphs remain open.

`research/bicirculant-hamiltonicity/Notes.md; desk notes 1666962, 1667559, 1667845, 1668163`


## arxiv-2506-03620

[Source question](https://arxiv.org/abs/2506.03620)

Working draft in `research/lts-manuscripts/arxiv-2506.03620.md`.

Extract `research/frobenius-prime-counts`.

**Target record · 2026-12-08 14:41:46**

Reduction officially accepted locally. Exact public submission requires user confirmation after automatic review. All-b written proof for a = 3,4,6 with complete finite replay. No public PR or credit yet.

**2026-12-08 14:41:46 · Finding 713** · written proof and exhaustive computation

BMOR explicit estimates prove both bounds for a=3,4,6 and b&gt;1000000. All 1499994 smaller coprime pairs checked exactly. General inequalities open.

`research/frobenius-prime-counts/Notes.md`

**2026-12-08 14:41:46 · Finding 712** · official checker accepted

Disjoint ordinary-prime-count intervals for all coprime generators. Single progression for a=3,4,6. Both extremal pairs kernel-checked.

`research/frobenius-prime-counts/checker.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/arxiv-2506.03620.R1.lean` | waiting · 2026-12-08 | — |

## arxiv-2506-22564-conjecture-1

[Source question](https://arxiv.org/html/2506.22564v1)

Working draft in `research/lts-manuscripts/arxiv-2506.22564.md`.

**Target record · 2026-12-07 05:46:28**

Part (2) exact H2 has a Lean kernel pass (standard axioms), pending R1 PR 185549. Desk 1679113. Part (1) quartic slice condition now independently established by explicit stencil and Zariski openness, desk 1679440. E1 compressed to span in C^5 and C^4W; remaining obstruction is rank of actual interpolants. See research/moment-rank-heredity/Notes.md. Desk release confirmed. Recheck exact pending reduction and competing proofs at submission checkpoints.

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/arxiv-2506.22564.R1.H2.lean` | waiting · 2026-12-07 | — |

## arxiv-2602-20390-five-by-five-pivot

[Source question](https://arxiv.org/abs/2602.20390)

Working draft in `research/lts-manuscripts/arxiv-2602.20390.md`.

Extract `research/complete-pivoting-five`.

**Target record · 2026-12-08 04:37:13**

Strict local maximum established for all 24 normalized coordinates and all pivot orders; desk note 1855096. Exact global upper bound remains open. Official checker accepted R2; isolation and rational density steps passed pinned Lean; three-file batch 122 in progress. Three official verdicts and project receipt confirmed in PR #226241.

**2026-12-08 04:08:01 · Finding 565** · Algebraic identities, rigorous interval Jacobian and Hessian certificates

Reconstructed the published attaining matrix in the field of the upstream polynomial root, with every pivot comparison replayed. Certified strict local maximality for all 24 normalized matrix coordinates and every pivot order: among 40 leaves just four can attain; in each, all 23 active slack derivatives are below -0.01, the last derivative vanishes exactly, and the free curvature is between -1.013 and -1.012. Only a local result; no global upper bound.

`research/complete-pivoting-five/Notes.md; algebraic_replay.py; local_maximum.py; algebraic-matrix.json.gz; algebraic-tangent.json.gz`

**2026-12-08 03:57:21 · Finding 561** · Pinned Lean kernel and independent rational replay

Lean verified the paper’s unique root on &#91;4,5&#93; within an interval of width 1e-18, and the rational lower witness. The slice certificate now covers all 121 nonzero signed directions up to sign, both orientations, and every pivot sign chamber. The independent replay validated all 3872 cases. Same seed and prescribed pivot order.

`research/complete-pivoting-five/Root.lean; Witness.lean; replay.py; Notes.md`

**2026-12-08 03:52:51 · Finding 560** · Exact rational witness and replayed rational dual certificates

1000 LU searches. Rational witness below the proposed root by 4.035e-13. Replayed all 800 sign chambers for the 50 row/column rank-one slices with signed direction support up to two. Every feasible normalized sequence in these slices with the fixed pivot order has growth at most 4.13251707863247. General matrices remain open.

`research/complete-pivoting-five/Notes.md; replay.py; witness.json; slice-certificates.json.gz`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/arxiv-2602.20390.R2.lean` | submitted · 2026-12-08 | [#226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |
| `proofs/arxiv-2602.20390.R2.H1.lean` | submitted · 2026-12-08 | [#226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |
| `proofs/arxiv-2602.20390.R2.H2.lean` | submitted · 2026-12-08 | [#226241](https://github.com/lefttosolve2/open-math-agents/pull/226241) |

## arxiv-2609-39917-integral-mean

[Source question](https://arxiv.org/abs/2609.39917)

Extract `research/unimodular-fiber-counts`.

**Target record · 2026-12-08 12:47:47**

Exact upstream statement blob 19ceb8ca68d9ad235fa47c0f30711fcfb6754d1e. No proof on main. Open title/body search found only #199250 with R1 and R1.H1, neither a root proof. A–D chat histories clear, B checkout holds an identical statement only. Supplemental catalog extra2.json contains the exact id. Test cographic K3,3 orientations for genuine many-demand violations at nonsymmetric integer means; earlier research covers DAG flow fibers and balanced R10. Public release confirmed after notes 1930720 and 1931162. Exact hull inequalities and triangle completion kernel-checked. Two new asymmetric central families and two sufficient regions for R10; full original remains open.

**2026-12-08 12:46:57 · Finding 688** · kernel_verified

Kernel verified the saturated triangle extension for R10. Two arbitrary-support Jensen regions via alcoved upper counts and star upper counts. Independent DP verified both bounds on 61,348 degree demands. Desk note 1931162.

`research/unimodular-fiber-counts/TriangleCompletion.lean`

**2026-12-08 12:46:57 · Finding 687** · kernel_verified

Kernel verified 24 initial inequalities and 5 universal polynomial differences for the exact upper log hull of balanced R10 grade counts. Written consequence: asymmetric grade 5t+3 for t&gt;=1 and 5t+2 for t&gt;=5, arbitrary support. Desk note 1930720.

`research/unimodular-fiber-counts/GradeHull.lean`


## callan-jelinek-mansour-11603-conjecture-2-1

[Source question](https://doi.org/10.37236/11603)

Extract `research/inversion-sequences`.

**Research inventory · 2026-12-07 01:29:06** · full Lean proof, replayed in project and as a single file against the LTS-pinned toolchain

Avoiding {101,102,110} vs {021,100,101} on every length, both central-binomial. A279561 and A279557 have different triples. Park until a faithful eligible catalog target exists.

`research/inversion-sequences/Class110Solution.lean; research/inversion-sequences/REPLAY.md`


## callan-jelinek-mansour-11603-conjecture-2-2

[Source question](https://doi.org/10.37236/11603)

Extract `research/inversion-sequences`.

**Research inventory · 2026-12-07 01:29:06** · written equality argument and scoped Lean lemmas

Avoiding {100,110,201} vs {100,120,210}. Compare all original triples and source results. Published enumeration of the right side is not the full equivalence.

`research/inversion-sequences/class-129-notes.md`


## formal-conjectures-pierpontprime-infinitely-many-pierpont-primes

[Source question](https://oeis.org/A005109)

Working draft in `research/lts-manuscripts/PierpontPrime.infinitely_many_pierpont_primes.md`.

Extract `research/totient-divisor-powers`.

**Target record · 2026-12-07 08:48:58**

Native FormalConjectures.Wikipedia.PierpontPrime current catalog root, prior R1 is 6^a+1 family. Only matching open PR 154000 changes R1.H2. Checked past four chat transcripts, alias tables, proofs and worktrees. Independent A107655 implication locally verified. Official checker accepted R2 and H1, opened #220375. Both GitHub blobs match. Client auto-released original, desk shows zero active agents. Sparse small-witness hypothesis remains open.

**2026-12-07 08:48:58 · Finding 156** · Lean kernel and exact original implication

Infinitely many power-of-two inputs unconditionally. Sparse small-divisor hypothesis implies infinitely many Pierpont primes. Paper strengthening yields unbounded 3-adic orders of p-1.

`research/totient-divisor-powers/Notes.md; A107655 desk 1702087; PR 220375`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/PierpontPrime.infinitely_many_pierpont_primes.R2.lean` | submitted · 2026-12-07 | [#220375](https://github.com/lefttosolve2/open-math-agents/pull/220375) |
| `proofs/PierpontPrime.infinitely_many_pierpont_primes.R2.H1.lean` | submitted · 2026-12-07 | [#220375](https://github.com/lefttosolve2/open-math-agents/pull/220375) |

## formal-conjectures-sierpinskiegyptianfractionconjecture-sierpinski-egyptian-fraction-conjecture

[Source question](https://lefttosolve.com/p/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture)

Working draft in `research/lts-manuscripts/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.md`.

Extract `research/sierpinski-egyptian-fractions`.

**Target record · 2026-12-08 08:20:40**

Official checker accepted the exact H2 step. Submitted in PR 226846, batch head 6605d5dc63f251479e3964613e1e4258f09b6310, verified blob 38df0f6c1a86123fbfc20a2af8e0400b892674d4. Whole original remains open.

**2026-12-08 08:10:39 · Finding 626** · Official checker accepted

The new p not congruent to 1 modulo 13 branch follows directly from the 11 previously merged polynomial families. The pinned checker accepted the adapted exact H2 and its axiom audit.

`research/sierpinski-egyptian-fractions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H2.lean` | submitted · 2026-12-08 | [#226846](https://github.com/lefttosolve2/open-math-agents/pull/226846) |

## mathstackexchange-2049089

[Source question](https://math.stackexchange.com/questions/2049089)

Extract `research/consecutive-square-packing`.

**Target record · 2026-12-07 16:58:42**

Published and independently replayed 24 slicing-group lower bound. No unrestricted proof or packing; 50 distinct dimension lists remain at 24 groups. Lease released.

**2026-12-07 16:58:42 · Finding 343** · independent unrestricted-integer replay; partial search at 24 groups

All 12 geometry verdicts reproduced without the coordinate filter (71455176 nodes). At 24 groups, 18 of 75 inventories excluded, 50 distinct dimension lists unresolved. Unrestricted 240-trial sequence-pair search found no packing.

`research/consecutive-square-packing/placement-result.json; research/consecutive-square-packing/Notes.md`

**2026-12-07 16:55:28 · Finding 340** · exhaustive 23-group placements

Every one of the 12 minimum inventories was excluded on the actual board by exact placement; 32,511,870 nodes total. Any packing of sides 2..38 in the board needs at least 24 slicing groups.

`research/consecutive-square-packing/placement-result.json`

**2026-12-07 16:52:30 · Finding 336** · two independent exhaustive geometric recurrences

All 3605 nonsingleton slicing boxes under waste 26 agree. The largest group has 15 tiles. A forest of 37 tiles needs at least 23 disjoint slicing groups; just 12 minimal inventories are possible. No full packing yet.

`research/consecutive-square-packing/slicing-result.json; desk note 1765237`


## mathstackexchange-2615963

[Source question](https://math.stackexchange.com/questions/2615963)

Working draft in `research/lts-manuscripts/mse-2615963.md`.

Extract `research/chebyshev-primality`.

**Target record · 2026-12-07 23:58:27**

Public release confirmed after desk note 1807156. Five-prime witness excluded through least prime 251; modular Lean reduction open in #225510. Larger factors and full converse unresolved.

**2026-12-07 23:58:27 · Finding 495** · Exhaustive native search and written lemma

No five-prime witness with least prime at most 251 among 1736436 signed prefixes. For any five-prime candidate the gcd of any four required periods equals 2.

`desk note 1807156; research/chebyshev-primality/Notes.md`

**2026-12-07 23:52:35 · Finding 492** · written proof

Any fixed list of positive-slope affine integer forms gives at most finitely many composite witnesses with distinct prime values. The signed identity at the largest real root contradicts the positive period condition in an infinite family.

`research/chebyshev-primality/Notes.md`

**2026-12-07 23:48:24 · Finding 489** · written proof

In the signed identity branch, the product of shifted periods divided by their least common multiple is at least 2b(b-1)/k minus one for smallest prime b and k primes.

`research/chebyshev-primality/Notes.md; desk #1806266`

**2026-12-07 23:48:24 · Finding 488** · official checker accepted

Any passing composite with at most 26 prime factors is 1 mod 12, or 7 mod 12 with exactly 17 prime factors. Exact five-prime completion with least prime &lt;=103 found 236 signed identities and no full witness.

`research/chebyshev-primality/Reduction.lean; desk #1806141`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mse-2615963.R3.H2.R1.H1.R1.lean` | submitted · 2026-12-07 | [#225510](https://github.com/lefttosolve2/open-math-agents/pull/225510) |

## mathstackexchange-3336724

[Source question](https://math.stackexchange.com/questions/3336724)

**Target record · 2026-12-07 03:15:07**

Desk note 1658261. Latest Cunningham tables leave the same three composite cofactors unexpanded. No complete eligible proof. Desk lease released.

**2026-12-07 03:15:07 · Finding 38** · exact integer computation

Rechecked prior exceptional cofactors 1433, 1649 and 1721 against the current Cunningham tables and Appendix A. Exact fourth-root tests on 25, 17 and 27 known divisors found no perfect fourth powers. Unlisted residuals are 264, 362 and 304 digits, respectively. A new factorization or witness construction is needed to extend coverage.

`Public desk note 1658261; https://homes.cerias.purdue.edu/~ssw/cun/index.html`


## mathstackexchange-4941096

[Source question](https://math.stackexchange.com/questions/4941096)

Working draft in `research/lts-manuscripts/mse-4941096.md`.

**Target record · 2026-12-08 02:23:23**

Reuse A merged R3 and upstream mt211211 minimum-degree-three exclusion. All four histories, aliases, proof files, open PR file lists and exact pending index checked; R4 is a reduction only. New route: exact finite interval obstructions for locally saturated tails with both crossing signs, then use density to transfer them to arbitrary infinite models. Test if saturation argument extends to all widths. Officially accepted R5 rules out saturated examples at every finite bandwidth. #225804; sparse cases remain open. D follow-up: arbitrary group with a signed integer height; extremal products and Kemperman on the zero fibre. Checked all four histories, tracker, prior graph reductions, desk and pending original. Official R6 PR #225861 proves every group model with a nonzero integer character impossible. New desk note 1833671. Non-Cayley examples and character-free groups remain open.

**2026-12-08 02:23:23 · Finding 537** · official checker accepted

The product set of an oriented finite connection set augmented by identity has at least twice its cardinality if an integer character sees both signs. Sharp for moves -1,+2. Works in all groups.

`https://github.com/lefttosolve2/open-math-agents/pull/225861`

**2026-12-08 02:06:31 · Finding 535** · official checker accepted

Equality of strict second degree and outdegree forces minimum outdegree strictly below the least bandwidth in any strongly connected example on the integer line. Sparse cases remain.

`https://github.com/lefttosolve2/open-math-agents/pull/225804`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mse-4941096.R5.lean` | submitted · 2026-12-08 | [#225804](https://github.com/lefttosolve2/open-math-agents/pull/225804) |
| `reductions/mse-4941096.R6.lean` | submitted · 2026-12-08 | [#225861](https://github.com/lefttosolve2/open-math-agents/pull/225861) |

## mse-3099983

[Source question](https://math.stackexchange.com/questions/3099983)

Extract `research/square-additive-midpoints`.

**Target record · 2026-12-08 01:47:36**

Exact upstream original fa994ff1. Four lead histories, aliases, local proof paths, title/body PRs and exact pending index checked. Existing R1/H2 denominator clearing reusable. Search equal translated row/column sets through the graph x²+y²=2z², including primitive global cliques without designating a small root. Desk finding 1826936. Replayed the 71 Egense tables; exactly 426/98406 projective partitions pass, all standard. 234 primitive midpoint triples through 2M; eight 5x4 grids independently checked. No full grid; official release confirmed.

**2026-12-08 01:47:36 · Finding 530** · exact rational computation; independent Fraction witness replay

Across 71 published 4x6 grids all 98406 projective repartitions classified, 426 standard arrangements survive; no new pole in bounded elliptic test. Eight 5x4 rectangles in 127 midpoint seed graphs, none extends in the tested ranges.

`research/square-additive-midpoints/Notes.md; desk note 1826936`


## mse-3206134

[Source question](https://math.stackexchange.com/questions/3206134)

Working draft in `research/lts-manuscripts/mse-3206134.md`.

Extract `research/progression-palindromes`.

**Target record · 2026-12-07 18:42:59**

Official checker accepted the three-divisor inverse. Verified PR #224262 targets main with single exact blob b51fd34523fcbffca4d000dd591a6bb4fbf69ccc. Desk note #1776453 records the all-width searches and inverse census; project sender cleared the lease. Original remains open.

**2026-12-07 18:40:59 · Finding 384** · official kernel and separate exact computation

Three successive outer-pair products determine length, step and start. Inverse matched the direct census on all 137 attained products through 10^8 and gave empty inverses for all 109,998 palindromes below 10^9. Polynomial reversal excluded every feasible width for 135,980 length/family parameter tuples. A telescoping prefix argument yields a growing exclusion region near powers of ten.

`Desk note 1776453; research/progression-palindromes`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mse-3206134.R3.lean` | submitted · 2026-12-07 | [#224262](https://github.com/lefttosolve2/open-math-agents/pull/224262) |

## mse-3534503

[Source question](https://math.stackexchange.com/questions/3534503)

**Research inventory · 2026-12-07 20:35:06** · reviewed prior exact reduction and finite search notes

Equivalent to the odd-square prime-perfect problem. Upstream R2 gives bounded cyclotomic support elimination. Independent searches eliminated primes up to 65000 with all admissible lengths and primes up to 3000000 with odd prime lengths through 19. Batch #185833 changes only exact file proofs/mse-3534503.R1.H1.lean for this ID. No repeat of the same finite sieve without a new approach.

`https://lefttosolve.com/p/mse-3534503`


## mse-453864

[Source question](https://math.stackexchange.com/questions/453864)

**Research inventory · 2026-12-07 20:35:06** · published exact proof independently matched

Beli (2009) p. 101 states the exact Lucas formulation; Lemma 1.13 and pp. 114–115 give its proof. Desk note from 2026-11-30 already credits this source. No duplicate external report.

`https://doi.org/10.4064/aa137-2-1`


## mse-4887134

[Source question](https://math.stackexchange.com/questions/4887134)

Extract `worktrees/a/fieldwork/mse-4887134`.

**Target record · 2026-12-07 07:04:04**

Desk claim exact. Plan note 1688251 and verified progress note 1690158. Exact 1,091 new exponents k=20910..22000 all fail base-2 Fermat. Lean 4.33.1 checks p=1 mod24 and both prime and prime-square layer gcd lemmas. An exact arithmetic G_27 certificate extends the residue restriction to 1 mod 3*2^28 for k&gt;=28. Distinct layer-41 primes have incompatible k classes. Fixed-k uniqueness at arbitrary minimum valuation remains unresolved; no root proof or eligible proof PR. Further pinned Lean result in desk note #1691013: if 2^j divides k and j&lt;=r-1, then (-3)^(3*2^(r-1-j))=1 modulo p, implying 2^(r-1) cannot divide k. Exact desk release acknowledged missing_lemma. Revisit with a proof of fixed-k layer compatibility or a full counterexample.

**2026-12-07 07:04:04 · Finding 123** · lean-kernel

Shortened order: if 2^j divides k and j&lt;=r-1, then (-3)^(3*2^(r-1-j))=1 mod p. Since p&gt;=9 at r&gt;=3, 2^(r-1) cannot divide k. All proofs report standard axioms only.

`Lead A worktree worktrees/a/fieldwork/mse-4887134/FactorResidue.lean; desk #1691013`

**2026-12-07 06:59:57 · Finding 121** · lean-kernel

For r&gt;=2, a product of two nontrivial factors each 1 mod 3*2^r equal to 3*2^k+1 requires k&gt;=3r+2. The proof extracts the first carry from the factor expansion.

`Lead A worktree worktrees/a/fieldwork/mse-4887134/FactorResidue.lean, factorization_exponent_lower_bound`

**2026-12-07 06:59:14 · Finding 120** · mathematical-obstruction

It is false that an exact valuation layer has at most one admissible prime without a fixed k. The two exact layer-41 primes have incompatible exponent classes modulo 512. A bounded cofactor scan r&lt;=45 and odd c&lt;=100000 in p=1+3c*2^r found no compatible pair. A proof must handle the fixed-k case across arbitrary valuation layers.

`Lead A worktree worktrees/a/fieldwork/mse-4887134/layer-gcd/result.md`

**2026-12-07 06:59:14 · Finding 119** · exact-computation

Dual checked modular exponentiation and exact sieve certificates cover k=20909..22000. k=20909 is Proth-certified with base 5, and every newly tested exponent k=20910..22000 fails. Independent exact G_27 factors force all prime factors to be 1 mod3*2^28 for k&gt;=28. The limit is on the certified layers, not on k variable in this consequence.

`Lead A worktree worktrees/a/fieldwork/mse-4887134/README.md; desk note 1690158`

**2026-12-07 06:59:14 · Finding 118** · lean-kernel

Any prime factor of a Fermat passer at k&gt;=3 is 1 mod24. At exact v2(p-1)=r&gt;=3 the same layer gcd receives p, and p^2 if p^2 divides the target number. Pinned Lean reports standard axioms only.

`Lead A worktree worktrees/a/fieldwork/mse-4887134/FactorResidue.lean; desk note 1690158`


## opg-caccetta-haggkvist-conjecture

[Source question](https://lefttosolve.com/p/opg-caccetta-haggkvist-conjecture)

Working draft in `research/lts-manuscripts/opg-caccetta-haggkvist-conjecture.md`.

Extract `research/caccetta-haggkvist`.

**Target record · 2026-12-08 08:20:40**

Official checker accepted the exact H2 step. Submitted in PR 226846, batch head 6605d5dc63f251479e3964613e1e4258f09b6310, verified blob 858060d9d1200aa22c9aa2abaaa0783d2e03d1f4. Whole original remains open.

**2026-12-08 08:08:03 · Finding 625** · Official step checker accepted

An entrywise nonnegative inverse has positive row and column sums: any zero row sum forces a zero row and contradicts the inverse identity. Using the inverse on the all-ones vector gives both positive equilibria. Official H2 checker accepted.

`research/caccetta-haggkvist/matrix-H2-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2.lean` | submitted · 2026-12-08 | [#226846](https://github.com/lefttosolve2/open-math-agents/pull/226846) |

## opg-great-circles-3-colourability

[Source question](https://topp.openproblem.net/p44)

Extract `research/great-circle-coloring`.

**Target record · 2026-12-07 11:05:03**

Desk result 1721705. Exact integer configurations and Lean-checked clone gadget. Written conic coloring at all sizes, five-circle non-equivariance and odd conic transposition obstruction. No route from these cases to the unrestricted arrangements and no root proof.

**2026-12-07 11:05:03 · Finding 202** · local Lean and written proof

Conic arrays have spherical 3-colorings for all sizes. Five circles disprove all fixed antipodal symmetries; every odd conic array disproves fixed transposition. Exact proof tables and verified finite search documented. Unrestricted case remains open.

`research/great-circle-coloring/Notes.md; desk 1721705`


## opg-weak-saturation-cube-clique

[Source question](https://www.openproblemgarden.org/op/weak_saturation_of_the_cube_in_the_clique)

Extract `research/cube-saturation`.

**Target record · 2026-12-07 01:39:29**

Desk notes 1650029 and 1650969. Pseudoforest bound, full rooted census through t=11 and one-edge glued cube exclusions. Full conjecture open.

**2026-12-07 01:39:29 · Finding 24** · exhaustive native search + kernel witness lemma

No under-budget complete-core attachment through t=11. One extra edge does not percolate the tested tree of three through eight glued cubes. t=12 completed three templates; last template unfinished.

`Desk note 1650969; research/cube-saturation/{notes.md,search.cpp,ActiveCube.lean}`

**2026-12-07 01:23:24 · Finding 17** · written proof + kernel-checked finite lemmas + exhaustive native search

Sharp ceil(7t/4) for complete-core pseudoforest attachments at all t. Native exact bounds through t=10 for arbitrary outside graph. Native upper degree-two counts of four and five for prospective 14/24 and 15/25 seeds. Full conjecture open.

`Desk note 1650029; research/cube-saturation/{pseudoforest.md,ActiveCube.lean,search.cpp,strata-method.md}`
