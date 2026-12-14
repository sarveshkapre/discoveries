# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## oeis-a008848

[Source question](https://oeis.org/A008848)

Working draft in `research/lts-manuscripts/oeis-a008848.md`.

Extract `research/square-divisor-chain`.

**Target record · 2026-12-07 14:45:22**

Native two-step obstruction through 10^13, or 10^14 with intermediate exponents at most 8. Desk notes 1751110 and 1751693. Officially checked unbounded prime-base length-three reduction in open PR 222311.

**2026-12-07 14:45:22 · Finding 294** · official checked reduction; open PR

The only prime-base coincident repunits with shorter length three and longer odd length are 31 in bases 2 and 5. Larger odd lengths are reduced by the sign of the smaller base power modulo the larger prime. Closed the length-three case with no numerical cutoff.

`https://github.com/lefttosolve2/open-math-agents/pull/222311`

**2026-12-07 14:40:07 · Finding 290** · exact native SAT exclusion

At the 10^14 cutoff for input prime powers, with all intermediate exponents &lt;=8, the 665136-row search was UNSAT under an independent bounded unary CNF encoding; 923156 clauses.

`research/square-divisor-chain/cnf.py`

**2026-12-07 14:35:17 · Finding 287** · exact native SAT exclusion

All 228011 allowed maximal prime powers &lt;= 10^13 plus source extras, arbitrary products and image valuations. 108720 possible second-stage rows initially; final 854 inputs and 246 images, UNSAT.

`research/square-divisor-chain/notes.md`

**2026-12-07 14:29:34 · Finding 286** · exact native SAT exclusion

For every maximal prime-power factor &lt;= 10^13, allowing the source extras, no nonunit solution with all sigma(x) exponents &lt;=20. 228011 input rows, 854 surviving into final exact constraints, UNSAT.

`research/square-divisor-chain/notes.md`

**2026-12-07 14:20:46 · Finding 281** · exact native computation

Every nonunit two-step square counterexample needs a maximal prime-power block above 10^12. No product bound or cap on intermediate exponents. Completed 78741-row search.

`research/square-divisor-chain/notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a008848.R1.H2.R1.H2.R1.lean` | submitted · 2026-12-08 | [#222311](https://github.com/lefttosolve2/open-math-agents/pull/222311) |

## oeis-a023189

[Source question](https://oeis.org/A023189)

Extract `research/prime-pattern-windows`.

**Target record · 2026-12-08 23:38:00**

Official reductions #230162 and #230175 open; both checked blob hashes match. Exact equivalence to fourteen long positive cases. Seven sufficient prime-tuple families, sharp maximal size ten. Original and step leases cleared by project batching; infinitude remains open.

**2026-12-08 23:41:36 · Finding 907** · pinned kernel checked finite witnesses

All seven template families have explicit verified instances. The decuple starts at 114063552419. All ten prime certificates and the six smaller instances passed Lean using standard axioms.

`research/prime-pattern-windows/Witnesses.lean`

**2026-12-08 23:38:00 · Finding 905** · official kernel accepted construction and lower bound

Six concrete prime sextuples and one decuple suffice for all original rows. Ten prescribed prime sites are necessary to force every inner site of the end-to-end gap of twelve composite by local obstructions. Verified exact submission blob a30d399d7e288b6d7e6cb0fdc998c0709d381955 in PR #230175.

`research/prime-pattern-windows/oeis-a023189.R1.H3.R1.lean; desk #1994704`

**2026-12-08 23:35:53 · Finding 904** · official kernel accepted equivalence

All 28 table rows equivalent to 14 width-13 positive recurrence claims, with dense rows requiring only positive primes. Reused nixhound necessity. Verified exact submission blob 63036ab06efe6fede35e1c0876ca395afadc7a08 in PR #230162.

`research/prime-pattern-windows/oeis-a023189.R2.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a023189.R2.lean` | submitted · 2026-12-08 | [#230162](https://github.com/lefttosolve2/open-math-agents/pull/230162) |
| `reductions/oeis-a023189.R1.H3.R1.lean` | submitted · 2026-12-08 | [#230175](https://github.com/lefttosolve2/open-math-agents/pull/230175) |

## oeis-a029790

[Source question](https://oeis.org/A029790)

Working draft in `research/lts-manuscripts/oeis-a029790.md`.

Extract `research/disjoint-power-digits`.

**Target record · 2026-12-08 09:01:27**

Open canonical statement on upstream bb9cc61e, no original proof, no open PR found by full identifier. Four lead histories, worktrees, research and aliases checked. Reuse the merged digit-alphabet reductions. Test a distinct family of periodic or nearly periodic suffixes for a 28th witness or an unconditional exclusion. Exact six-family periodic classification officially accepted; exhaustive 45-alphabet search through 60 digits found exactly 17 published two-digit terms. Native release confirmed. Public A029790 submission held by automatic approval review pending explicit permission. Root open.

**2026-12-08 09:01:13 · Finding 634** · official partial classification and independent exhaustive search

Kernel accepts an exact eight-value classification for unbounded repetitions over six block/tail width pairs. Checked all 45 two-digit alphabets through 60 decimal positions by independent prefix/suffix search, 332832750 candidate joins, reproducing exactly 17 listed terms. Alphabet 7,8 checked through 66. No 28th witness. Remaining alphabets and unbounded irregular lengths unresolved.

`research/disjoint-power-digits/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a029790.R1.H1.R1.H1.R1.lean` | waiting · 2026-12-08 | — |

## oeis-a030127

[Source question](https://oeis.org/A030127)

Working draft in `research/lts-manuscripts/oeis-a030127.md`.

Extract `research/somos-integrality`.

**Target record · 2026-12-07 17:41:41**

Desk 1770389; no witness through 100000. Odd-order weighted row proof prepared for batching; uniform arithmetic obstruction open.

**2026-12-07 17:41:18 · Finding 361** · pinned Lean odd-order row theorem and exact native scans

Every order 8..100000 tested; 65 first passes and zero simultaneous passes. Linear sliding weighted prefix rows; binary sections evaluate either order parity in polylogarithmic ring operations. At n=160 and 256 previous first-residue family patterns fail.

`research/somos-integrality/Notes.md, LinearRows.lean, sections.py, scan.cpp`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a030127.R1.H2.R1.lean` | submitted · 2026-12-07 | [#223788](https://github.com/lefttosolve2/open-math-agents/pull/223788) |
| `proofs/oeis-a030127.R1.H2.R1.H1.lean` | submitted · 2026-12-07 | [#223788](https://github.com/lefttosolve2/open-math-agents/pull/223788) |

## oeis-a037055

[Source question](https://oeis.org/A037055)

Working draft in `research/lts-manuscripts/oeis-a037055.md`.

Extract `research/digit-one-minimum`.

**Target record · 2026-12-08 00:39:53**

Checked main and all lead histories; pending #96895 and #192291 touch child proofs only. Reusing near-repdigit tools to test the exact minimum identity. Official reduction PR #225611 verified exact blob 0ef834571e778dbc25dc608fe80ec19eb2642def. Exact finite cases 2..300 and 1001 (1002-digit prime); broader probable evidence. Desk note 1813702; batch released lease. General safe witness/undercutting remains open.

**2026-12-08 00:39:53 · Finding 507** · FLINT exact primality proof plus checked prefix criterion

The 1002-digit prime five ones, digit 3, then 996 ones proves the original at n=1001 beyond the b084673 table. Other 199 consecutive and 24 sieve-selected lengths retain probable-prime status.

`research/digit-one-minimum/proven-1001.txt`

**2026-12-08 00:37:22 · Finding 506** · official checker and exact external finite verification

The only non-one rivals below twice 10^n are one followed by n threes, sevens, or nines. Even n rules out threes. Any ones-prime below the first rival proves the original at that count. FLINT proved witnesses for all n=2..300. Probable witnesses for 1001..1200. Desk note 1813702.

`research/digit-one-minimum/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a037055.R2.lean` | submitted · 2026-12-08 | [#225611](https://github.com/lefttosolve2/open-math-agents/pull/225611) |

## oeis-a037059

[Source question](https://oeis.org/A037059)

Working draft in `research/lts-manuscripts/oeis-a037059.md`.

Extract `research/near-repdigit-primes`.

**Target record · 2026-12-07 10:08:55**

PR 220722 open. Official checker accepted width reduction and complete classification of every short prime with n threes. Equivalence holds without assuming prime existence. The short-width condition remains open; targeted counterexample search continues.

**2026-12-07 10:11:54 · Finding 185** · bounded computational screen

All 160 residue-sieve-ranked lengths drawn from 601..1500 have base-2 Fermat survivors; 25315 modular tests. Does not certify primality. Disjoint follow-up covers remaining lengths 601..1000.

`research/near-repdigit-primes/three-screen-160.txt`

**2026-12-07 10:08:55 · Finding 184** · official kernel accepted

PR 220722 open. Official checker accepted width reduction and complete classification of every short prime with n threes. Equivalence holds without assuming prime existence. The short-width condition remains open; targeted counterexample search continues.

`https://github.com/lefttosolve2/open-math-agents/pull/220722`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a037059.R2.lean` | submitted · 2026-12-07 | [#220722](https://github.com/lefttosolve2/open-math-agents/pull/220722) |
| `proofs/oeis-a037059.R2.H2.lean` | submitted · 2026-12-07 | [#220722](https://github.com/lefttosolve2/open-math-agents/pull/220722) |

## oeis-a037061

[Source question](https://oeis.org/A037061)

Extract `research/prime-digit-fours`.

**Target record · 2026-12-07 12:09:22**

Infinite simultaneous obstruction to any finite collection of rational-slope position windows. No full periodic cover. n=1..100 prime-certified, 101..600 probable-prime survivors. Notes 1732746, 1732968; public lease released.

**2026-12-07 12:09:22 · Finding 236** · written proof and exact modular checks

Any fixed finite family of bounded windows around rational fractions of the digit length can be composite simultaneously on an infinite arithmetic progression, for all 16 shapes. Whole conjecture open.

`research/prime-digit-fours/Notes.md; public desk notes 1732746, 1732968`


## oeis-a037071

[Source question](https://oeis.org/A037071)

Working draft in `research/lts-manuscripts/oeis-a037071.md`.

Extract `research/nine-digit-prime`.

**Target record · 2026-12-07 10:55:23**

Original open. Two officially checked files submitted in PR #220903. Local desk lease released. See 101 certified finite instances and the fixed-modulus obstruction.

**2026-12-07 10:55:23 · Finding 200** · verified

A fixed modulus cannot cover all replacement positions at sufficiently large lengths. Independently certified primes at every count 1401 through 1500 and also 4970. Lean kernel directly checked 1411- and 4971-digit examples. PR #220903 supplies a reduction and its Lucas certificate soundness proof.

`research/nine-digit-prime/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a037071.R2.H1.R1.lean` | submitted · 2026-12-08 | [#220903](https://github.com/lefttosolve2/open-math-agents/pull/220903) |
| `proofs/oeis-a037071.R2.H1.R1.H2.lean` | submitted · 2026-12-08 | [#220903](https://github.com/lefttosolve2/open-math-agents/pull/220903) |

## oeis-a051237

[Source question](https://oeis.org/A051237)

Working draft in `research/lts-manuscripts/oeis-a051237.md`.

Extract `research/prime-pyramid-limit`.

**Target record · 2026-12-07 16:30:19**

Official checker accepted the spanning-path reduction and the finite lexicographic step. Both audited blobs are in PR #222938; H2 alone remains. Written proof note 1759022. Original uncredited.

**2026-12-07 16:30:19 · Finding 333** · checked and submitted

Official checker accepted the spanning-path reduction and the finite lexicographic step. Both audited blobs are in PR #222938; H2 alone remains. Written proof note 1759022. Original uncredited.

`https://github.com/lefttosolve2/open-math-agents/pull/222938`

**2026-12-07 16:02:40 · Finding 323** · locally Lean checked

Pinned Lean accepted nonempty greedy candidate sets by Euclid, positivity, freshness, prime adjacency, minimality and no duplicates against the exact main statement. The bounded-deletion spanning-path theorem and full Lean result remain open.

`research/prime-pyramid-limit/Greedy.lean`

**2026-12-07 15:57:30 · Finding 321** · written proof using cited graph results; incomplete Lean

The bounded-deletion prescribed-endpoint lemma of JinhyeokYun (#145196, based on Yue-Feng She and Lo-Patel) and Katsurado prefix criterion prove the original entrywise limit on paper. Choose greedy prefix length k or k+1 opposite in parity to n; for odd n also remove n+1. Formal spanning-path input remains outstanding.

`research/prime-pyramid-limit/Notes.md; public desk note 1759022`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a051237.R1.lean` | submitted · 2026-12-07 | [#222938](https://github.com/lefttosolve2/open-math-agents/pull/222938) |
| `proofs/oeis-a051237.R1.H1.lean` | submitted · 2026-12-07 | [#222938](https://github.com/lefttosolve2/open-math-agents/pull/222938) |

## oeis-a056921

[Source question](https://oeis.org/A056921)

Extract `research/oliveri-recurrence`.

**Target record · 2026-12-07 12:43:31**

Desk 1737684 and 1738080. Official release confirmed. Two-gate search across 1032125 primes without a counterexample. Known companion and its square independently reproduced. Pinned Lean exact trace divisibility; written proof of trace period p^2. Universal claim unresolved.

**2026-12-07 12:43:31 · Finding 246** · local Lean proof plus exact computation and written trace polynomial identity

Pinned Lean checked integral trace shift and exact p-divisibility at p=3 mod 4. Written trace polynomial X^p-X yields least period p^2. Square-root sized polynomial verifier reproduced known companion-square residue. Fresh interval &#91;283347223,289347223&#93;, 307933 primes, both gates empty. Three search intervals without hits total 1032125 primes.

`research/oliveri-recurrence/TraceShift.lean; research/oliveri-recurrence/Notes.md; desk 1738080`

**2026-12-07 12:30:44 · Finding 244** · completed exact modular computation, with original recurrence spot checks

Both prime tests swept 244766 primes in &#91;14681065,18750938&#93; and 479426 in &#91;29195055,37500876&#93;. Neither interval contains a direct or companion hit. Positive-control interval independently reproduced with C++ and Python.

`research/oliveri-recurrence/Notes.md`

**2026-12-07 12:28:24 · Finding 243** · direct original recurrence and independent matrix products

Direct residue checks agree on both half-period forms for all 167 odd primes through 997 and reproduce the published companion prime 24305299; unique hit across 1188 primes in the interval 24295000..24315000.

`research/oliveri-recurrence/search.py`


## oeis-a069748

[Source question](https://oeis.org/A069748)

Extract `research/seven-leading-palindromic-cubes`.

**Target record · 2026-12-09 01:33:32**

PR 230960 excludes seven-leading roots with at least 3h zeros around an h-digit positive middle word. Exact blob verification and checker receipts saved. Root and residual remain open. Desk lease released.

**2026-12-09 01:33:32 · Finding 934** · Official checker accepted; exact GitHub blobs verified

Two reflected cube digit positions suffice for any isolated middle word of length h when both zero runs are at least 3h long. Example 700094490007 shows that the two tests do not suffice at every shorter gap.

`research/seven-leading-palindromic-cubes/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a069748.R1.H1.R1.lean` | submitted · 2026-12-09 | [#230960](https://github.com/lefttosolve2/open-math-agents/pull/230960) |
| `proofs/oeis-a069748.R1.H1.R1.H2.lean` | submitted · 2026-12-09 | [#230960](https://github.com/lefttosolve2/open-math-agents/pull/230960) |

## oeis-a072567

[Source question](https://oeis.org/A072567)

Extract `research/symmetric-zarankiewicz`.

**Target record · 2026-12-08 22:32:09**

GitHub #229785 OPEN. Sharp equality at seven orders; symmetric witnesses through 24. Nine finite upper bounds and general orders &gt;=25 remain. Root and child desk claims released. Prior competing #218482 has R1 only.

**2026-12-08 22:32:09 · Finding 888** · exact enumeration and invariant

Of 144 order-22 weight-108 Kyoto entries, 96 admit a symmetric relabeling. 24 of the 48 failures have equal side degree multisets. Explicit unique-degree-3 neighborhood mismatch &#91;4,5,6&#93; vs &#91;5,5,6&#93; precludes side swapping; other matrices at this order attain the same weight symmetrically.

`research/symmetric-zarankiewicz/Notes.md; catalog.py; desk note 1986631`

**2026-12-08 22:32:09 · Finding 887** · official checker accepted

Restricted row pair counting and trimming give sharp unrestricted upper bounds for n=6,10,11,12,18,19,20, attained by explicit symmetric matrices. All required symmetric witnesses at orders 6..24 passed. Nine numerical upper bounds and n&gt;=25 remain.

`research/symmetric-zarankiewicz/oeis-a352801.R1.H2.R2.lean; PR #229785; desk note 1986632`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a352801.R1.H2.R2.lean` | submitted · 2026-12-08 | [#229785](https://github.com/lefttosolve2/open-math-agents/pull/229785) |

## oeis-a073761

[Source question](https://oeis.org/A073761)

Working draft in `research/lts-manuscripts/oeis-a073761.md`.

Extract `research/repeating-decimal-balance`.

**Target record · 2026-12-07 16:52:37**

Official checker accepted and #223198 contains exact blob 40ba1233cc8606fc83505fa4f4cd3c5817612705. It rules out index two and adds a necessary zero-count bound. The original remains open.

**Research inventory · 2026-12-07 16:52:37** · officially checked partial proof and exact computation

Officially checked full index-two obstruction and necessary bound for two zero runs. No counterexample among 2937 new short-period primes.

`research/repeating-decimal-balance/Notes.md`

**2026-12-07 16:52:37 · Finding 338** · official kernel accepted

Verified the weighted odd-character obstruction and full index-two exclusion, plus a stronger bound from two disjoint zero runs. Higher indices remain open.

`https://github.com/lefttosolve2/open-math-agents/pull/223198`

**2026-12-07 16:28:32 · Finding 330** · pinned Lean and exact computation

Extended the bounded short-period search to p=4 billion with the explicit period cutoffs in the notes. Verified two disjoint zero runs and nonvanishing of the primitive odd character weighted sum; index-two bridge in progress.

`research/repeating-decimal-balance/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a073761.R1.H2.R2.lean` | submitted · 2026-12-07 | [#223198](https://github.com/lefttosolve2/open-math-agents/pull/223198) |

## oeis-a074636

[Source question](https://oeis.org/A074636)

Extract `research/floor-division-orbits`.

**Target record · 2026-12-07 15:02:49**

Desk released missing_lemma. Exact signed inverse theorem kernel checked and published in notes 1753551 and 1753571; a(2483)=1383978668 and all starts through 5000 terminate; the largest first zero is 2350303157 for 2850 and 4563. Unknown: global coverage of all seeds by the backwards trees rooted at zero.

**2026-12-07 15:02:49 · Finding 299** · pinned Lean kernel, standard axioms

For each y=a-b, ab&lt;=k&lt;(a+1)(b+1), all nonzero predecessors are classified by the split a(b+1); exactly two at ab and none at a(b+1) when k&gt;0. Existence of the cell is proved. Only the step inverse is settled.

`research/floor-division-orbits/Inverse.lean; desk 1753551, 1753571`

**2026-12-07 15:02:49 · Finding 298** · exact finite computation independently replayed

Positive starts n=1..5000 all reach zero. a(2483)=1383978668 and a(2850)=a(4563)=2350303157, the maximum on this prefix. The latter two first merge at time 8620. Signed single-step native replay recovers both long stopping indices. The block algorithm reproduces all 2000 published values.

`research/floor-division-orbits/orbit.py; research/floor-division-orbits/check_range.py; research/floor-division-orbits/replay.cpp; desk 1752655, 1753551`


## oeis-a076361

[Source question](https://oeis.org/A076361)

Working draft in `research/lts-manuscripts/oeis-a076361.md`.

Extract `research/divisor-sum-commutation`.

**Target record · 2026-12-08 10:48:59**

Public release confirmed. Desk notes 1903087, 1904463 and 1905605. Four-multiplier reduction and repeated-factor bound passed official checker. Eight-factor cover passed local axiom audit. Full sieve application unformalized; batch 132 at fork 89032ff1c2c4367452bb5291f608faa6d0e935a8; GitHub PR creation returned HTTP 502. Reopening own original for exact prime progression counting and formal sieve dependency audit, after checking four chat histories, aliases, upstream tree and pending PRs. Pinned Lean verified the exact prime residue bijection, totient normalization, inclusive BV count and summed error for every odd divisor set at D=t^8, exact rounded cutoff t^2, and finite lower-weight counting/payment. Desk note 1912499. External Mertens theorem matches odd-prime local factors. External analytic assembly remains; complete original unverified. Public release confirmed. Checked partial submissions are open in #227090. Original remains unresolved.

**2026-12-08 10:19:08 · Finding 654** · pinned Lean kernel; public desk note

Pinned Lean verified the exact prime residue bijection, totient normalization, inclusive BV count and summed error for every odd divisor set at D=t^8, exact rounded cutoff t^2, and finite lower-weight counting/payment. Desk note 1912499. External Mertens theorem matches odd-prime local factors. External analytic assembly remains; complete original unverified.

`research/divisor-sum-commutation/ProgressionCounts.lean`

**2026-12-08 09:38:45 · Finding 645** · Pinned Lean full conditional implication, three standard axioms

Proved that unbounded squarefree survivors for 4m-1 at the t^17 cutoff imply the exact original statement for A076361. Public note 1905605.

`research/divisor-sum-commutation/EightFactors.lean:infinite_of_coarse_sieve`

**2026-12-08 09:36:26 · Finding 643** · Lean-checked finite cover through eight factors

Rows 5 to 8 allow X=t^17 and deploy the existing Rosser comparison at s=4. Full application and dependency integration remain open.

`research/divisor-sum-commutation/EightFactors.lean`

**2026-12-08 09:24:57 · Finding 640** · Checked arithmetic and written analytic argument

Four multipliers cover all squarefree rough shifted prime cofactors with at most four prime factors. Linear sieve and Bombieri-Vinogradov yield enough candidates. Root awaits formal analytic estimate.

`Project note 1903087; research/divisor-sum-commutation/oeis-a076361.R1.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a076361.R1.lean` | submitted · 2026-12-08 | [#227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) |
| `proofs/oeis-a076361.R1.H2.lean` | submitted · 2026-12-08 | [#227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) |

## oeis-a077594

[Source question](https://oeis.org/A077594)

Extract `research/reverse-add-thirteen`.

**Target record · 2026-12-07 21:15:45**

Released missing_lemma, notes 1793586/1794016/1794139. All inverse histories for doubled endpoints shifts 26..32 have maximum 12. All-length nine early visit classification written; no 13 visits through step 120 in 207853 classified seeds of length 38..72, nor by step 202 in 13122 independently spaced copies. No root proof. Revisit with a mechanism for separated returns or nonstandard seed patterns.

**2026-12-07 21:15:45 · Finding 429** · exact finite computation

DEAD END: Updating note 1793586, the exact inverse searches also finished for s=29 (last nonempty depth 68) and s=31 (66). Thus for every s=26..32 the maximum palindrome count of ANY history ending at E*(10^s+1), E=88352682264077046228625388, is exactly twelve. Shifts 33..36 exceeded the earlier node limit. Updating note 1794016, I exhausted all 207853 palindromic binary-digit seeds of widths 38..72 with gaps at least four, through step 120. Their counts of 10, 11, 12 visits were 138522, 69287, 44. A separate search tested 13122 seeds of 8 or 9 copies of 10001, with four independent gaps in 26..34 reflected about the center, through step 202. All had the twelve guaranteed visits and no additional visit by that cutoff. Sources of remaining uncertainty include other starting patterns, differently spaced copies and later returns. I have no finite witness or uniform bound; releasing for another approach.

`desk note 1794139; research/reverse-add-thirteen/histories.py`

**2026-12-07 21:15:45 · Finding 428** · written proof and finite checks

DONE: Written all-length characterization of the 10001 visit pattern through step 11. A positive seed A has palindromes at 0,1,2,3,5,8,9,10,11 iff A is a decimal palindrome with digits 0,1 and its ones are at least four positions apart. The separated-one sufficient condition is in the earlier desk work. For necessity: four consecutive palindromes require three carry-free doublings, so the seed is binary. Step 4 is 16A, with reversal 61A. Step 5 is 77A, a symmetric raw convolution with no boundary carry. A symmetric raw sum with binary carries and no boundary carries can yield a palindrome only with zero carries: opposite output digits force both incoming carries and outgoing carries equal at mirrored positions, hence the carries have period two with adjacent zero boundary values. Thus step 5 is palindromic iff there are no adjacent ones. Then step 6 is 154A, computed without carries, and step 7 is 605A. With K={k: digits k and k+2 of A are both one} (units at zero), the only outgoing carries in 605A are at k+2. Reflection of those carries gives R^8(A)=1111A-99*sum_{k in K}10^(k+1). Regard 1111A as depositing a unit in four adjacent columns starting at each one. Each correction moves a unit from k+3 to k+1 within the same interval. The resulting coefficients are genuine digits between 0 and 3. Any overlapping intervals have a connected component with more units than columns, forcing a digit at least two. Four consecutive visits at 8..11 require binary digits there, hence all gaps are at least four. Conversely disjoint intervals leave a binary palindrome at 8. Independent direct arithmetic checked the identity and characterization on all 98,302 binary palindromes through 31 digits. Exhausting the 7,536 separated palindromes of widths 38..52 through step 120 gave no thirteenth visit. All visited at step 17, and 3,333 also visited at 15. These last two observations are finite. No whole proof or counterexample.

`desk note 1794016; research/reverse-add-thirteen/Prefix.md`

**2026-12-07 21:11:25 · Finding 427** · exact finite external computation

DONE: Exhaustive backward searches rule out a 13-palindrome history ending at E*(10^s+1) for E=88352682264077046228625388 and s=26,27,28,30,32. The maximum is exactly 12 in each case. The last nonempty inverse depths are 66,64,54,63,69 respectively. This includes arbitrary starting integers and arbitrary intermediate nonpalindromes. Represent an integer by its decimal width and outside-in mirrored digit sums, which determine its forward image. In each inverse layer track the number of later palindrome visits. A two-ended decimal carry transducer computes exact preimages separately for palindromic and nonpalindromic images, stored as tries with shared suffixes; keep both possible predecessor widths and stop only when every language empties. Direct forward replay confirms the maximizing seeds. As controls this reproduced the base endpoint's known 12 and all endpoint maxima up to 3000 by an independent exhaustive forward computation. The 250000-node limit interrupted shifts 29,31,33,34,35,36, so they remain open. These endpoint-specific computations do not rule out a thirteenth visit after E, elsewhere, or even after its copies.

`desk note 1793586; research/reverse-add-thirteen/histories.py`


## oeis-a079104

[Source question](https://oeis.org/A079104)

Extract `research/monotone-four`.

**Target record · 2026-12-08 22:35:06**

Project released the original lease on send. Official checker accepted the deletion reduction and constrained lower bound; open batch #229773. Two complete native scorers agree n=17..24, no mixed minima; nonmultiple n&gt;=25 still needs a structural strict bound.

**2026-12-08 22:35:29 · Finding 890** · verified public fork branch

Both official-checker blobs verified against public batch source 61bd52a9f1. On the 22:35 UTC read, upstream PR metadata pointed at the previous one-file commit. The PR manifest lists both. Do not open a second PR for the child.

`https://github.com/lefttosolve2/open-math-agents/pull/229773`

**2026-12-08 22:35:06 · Finding 889** · exhaustive native computation

All 24 level frontiers agreed under chain joining and triple-rectangle insertion counts, and direct brute force matched n&lt;=10. n=19..24 optimum counts 3750,3750,1250,3750,3750,1250, all one orientation. At n=18 the exact mixed minimum is 50; even all mixed deletions only give ceil(19*50/15)=64 versus B(19)=65. The deletion average alone cannot close the next residues.

`research/monotone-four/Enumerate.cpp; research/monotone-four/counts-through-24.txt`

**2026-12-08 22:30:16 · Finding 886** · official checker accepted

A four-set survives n-4 deletions. A mixed pair survives some deletion if n&gt;8. At multiples of three the sharp mixed and weak bounds at the preceding size yield them at the next. Reversing three balanced intervals attains the upper bound. A second checker receipt proves the classical constrained lower bound at every length by rank decomposition and a binomial tangent bound.

`research/monotone-four/oeis-a079104.R2.lean; PR #229773; constrained-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a079104.R2.lean` | submitted · 2026-12-08 | [#229773](https://github.com/lefttosolve2/open-math-agents/pull/229773) |
| `proofs/oeis-a079104.R2.H1.lean` | submitted · 2026-12-08 | [#229773](https://github.com/lefttosolve2/open-math-agents/pull/229773) |

## oeis-a084827

[Source question](https://oeis.org/A084827)

Extract `research/ball-packing-shell`.

**Target record · 2026-12-09 01:00:12**

Verified open PR #230690 and exact projection reduction hash. Nine endpoint tests now require one fewer center on the boundary. Twenty larger endpoints remain. Published Tammes optima for 13 and 14 points settle volumes 27 through 31 when combined with this theorem and the parent lower bounds.

**2026-12-09 00:59:27 · Finding 925** · official checker

For 2 ≤ r and r² ≤ r+4, k+1 centers in a ball of radius r with mutual separations ≥2 exist iff k such centers can be placed on its boundary. Converts 9 of 29 large-volume tests into boundary-only tests. The Tammes theorems imply table values 13 and 14 through volume 31. These external optima are not imported in Lean.

`research/ball-packing-shell/Projection.lean; research/ball-packing-shell/verdict.json; https://cohn.mit.edu/spherical-codes/`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a084827.R1.H2.R1.lean` | submitted · 2026-12-09 | [#230690](https://github.com/lefttosolve2/open-math-agents/pull/230690) |

## oeis-a085450

[Source question](https://oeis.org/A085450)

Working draft in `research/lts-manuscripts/oeis-a085450.md`.

Extract `research/prime-prefix-power-sums`.

**Target record · 2026-12-08 13:08:14**

Original main blob 115576a368f1f51d62d7c044bd688590d8191e67. No root proof on main or in open title search. #171153 changes only reductions/oeis-a085450.R1.lean (finite exponent cut). Four chat histories, original and related sequences, local proof paths and tracker checked. Investigate prime divisor obstruction, distribution of witnesses over exponent classes and hard exponent 656. Officially accepted R2, documented in desk note 1929878. Public desk confirmed release. Canonical branch 7f0f5ea6e261c38b7d90e6d97fc8674c640ed66f contains only the checked reduction. Batch 133 is tracking PR confirmation. Refreshed single-file batch branch 3cea62cbdad4c042c21a2d7560fad2b2704209b4; same blob aa06229bbe1c365284adac5176e00c74a01cb03a. GitHub PR creation HTTP 500 also confirmed in Chrome. Credential-free public body used in retries. Batch 133 confirmed as one-file PR 227546. Public head 291d2712f452c82853428b516924b31adae0fbee contains checked reduction blob aa06229bbe1c365284adac5176e00c74a01cb03a.

**2026-12-08 12:22:12 · Finding 684** · kernel_verified

The Lean kernel checked trialBlock_eq. Square-root bounded trial division gives exactly the same prime-prefix list as the upstream primality predicate. Its proof uses only the three standard axioms. The costly default primality pilot was superseded; no full 24-length kernel verdict yet.

`research/prime-prefix-power-sums/TrialPrime.lean`

**2026-12-08 12:06:18 · Finding 677** · integer replay and generic kernel theorem

A search of 1169 lengths with period dividing 55440 covers 41454 exponent classes. A 24-length subset covers 39000. Period.lean verifies the general transfer from finite modular checks to every exponent in the class. The candidate reduction is in official checking. The prime-factor obstruction appears in P. W. Dyson’s 2021 comment on A111441.

`research/prime-prefix-power-sums/Notes.md`

**2026-12-08 11:49:21 · Finding 673** · kernel checked

For p dividing m, if p-1 divides a positive exponent n then m cannot divide the prefix power sum. Therefore n=M! simultaneously excludes every prefix 2 through M, defeating every finite-cover approach for the full conjecture.

`research/prime-prefix-power-sums/Obstruction.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a085450.R2.lean` | submitted · 2026-12-08 | [#227546](https://github.com/lefttosolve2/open-math-agents/pull/227546) |

## oeis-a085807

[Source question](https://oeis.org/A085807)

Working draft in `research/lts-manuscripts/oeis-a085807.md`.

Extract `research/toeplitz-band-minimum`.

**Target record · 2026-12-07 06:21:45**

Verified upstream statement f34e2e9077185fd65147c0ae9cf469920699e411 and absence of root proof on current main. Four-lead history and worktrees have only the upstream reductions. No open root or matching batch PR. Adjacent-swap reduction and complementary matrix relabeling are already on main; search for a structured counterexample to the original minimum and validate its exchange route. Child reduction sent in PR 219832. Official checker accepted. Local cofactor insertion, 144/n^2 subminor bound and neighboring-minor theorem passed pinned Lean. Root open. Terminal H1 proof officially accepted; awaiting prerequisite PR 219832. Desk 1684645, release confirmed; unrestricted minimum remains.

**2026-12-07 06:21:45 · Finding 106** · official checker accepted

All orders n&gt;6: the terminal max(2,1+n/152) band scores are antitone and rearranging these bands cannot decrease the permanent. Exact child H1 proof passed; parent PR 219832 must merge before client accepts the follow-up. Desk note 1684645.

`research/toeplitz-band-minimum/terminal-checker-verdict.json`

**2026-12-07 06:04:39 · Finding 98** · written theorem; kernel-checked comparison; exact search

All permutations of max(2, 1+floor(n/152)) outer bands preserve the minimum for n&gt;=7. Project reduction makes terminal monotonicity and the remaining profiles explicit.

`research/toeplitz-band-minimum/Notes.md; desk #1682143`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a085807.R2.H1.R1.lean` | submitted · 2026-12-07 | [#219832](https://github.com/lefttosolve2/open-math-agents/pull/219832) |
| `proofs/oeis-a085807.R2.H1.R1.H1.lean` | waiting · 2026-12-07 | — |

## oeis-a085910

[Source question](https://oeis.org/A085910)

Extract `research/prime-gap-rearrangement`.

**Target record · 2026-12-09 01:09:05**

Official check accepted the exact finite-even-multiplicity equivalence for the greedy rearrangement. Public reduction PR #230763, blob f20570c8c44020cbdaa7c045145346bfbf4bbc6b. Original arithmetic obligations remain open.

**2026-12-09 01:08:14 · Finding 928** · officially checked reduction

The greedy assignment swaps successive positive-index occurrences of each gap in consecutive pairs, sending the last of a finite odd-size gap class to zero. Bijectivity onto odd primes is equivalent to every finite gap class having even cardinality. Remaining number-theoretic questions are singleton gaps and parity for repeated finite gaps.

`research/prime-gap-rearrangement/Reduction.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a085910.R1.lean` | submitted · 2026-12-09 | [#230763](https://github.com/lefttosolve2/open-math-agents/pull/230763) |

## oeis-a087212

[Source question](https://oeis.org/A087212)

Extract `research/square-digit-grids`.

**Target record · 2026-12-08 10:28:30**

Public release confirmed after note 1909424. All large polynomial-square grids and constant-block inflations ruled out. Decimal question remains open. Reopened after four-lead history, official desk, exact upstream and PR/alias checks for cyclic rotations and periodic tile search. Seven consecutive nonzero-ending squares cannot have successive overlaps even modulo 64, by a kernel-checked decreasing rank on square residues modulo 128. Every valid grid of order &gt;=7 has a break. Complete classification of Hankel grids (orders 1 and 2 only, exact enumeration of 1..6), no periodic bottom blocks of width &lt;=7 at orders 14..140. Desk note 1913952; public claim released. Original open.

**2026-12-08 10:28:30 · Finding 656** · pinned kernel and exact enumeration

Seven consecutive nonzero-ending squares cannot have successive overlaps even modulo 64, by a kernel-checked decreasing rank on square residues modulo 128. Every valid grid of order &gt;=7 has a break. Complete classification of Hankel grids (orders 1 and 2 only, exact enumeration of 1..6), no periodic bottom blocks of width &lt;=7 at orders 14..140. Desk note 1913952; public claim released. Original open.

`research/square-digit-grids/SlidingSquares.md`

**2026-12-08 10:01:33 · Finding 651** · written proof and exact computation

Classified integer polynomial squares with contiguous coefficients in {1,4,9}: 1, 4, 9, 144, 441, 44944. The units column excludes every base-independent polynomial-square grid of order &gt;=7. A separate two-digit residue excludes constant-block inflation. Public note 1909424.

`research/square-digit-grids/PolynomialSquares.md`


## oeis-a087485

[Source question](https://oeis.org/A087485)

Working draft in `research/lts-manuscripts/oeis-a087485.md`.

Extract `research/deficiency-six`.

**Target record · 2026-12-08 01:53:40**

Public release confirmed. Desk 1819506 and 1821165 record global bounds. Official checker accepted the signed factor-pair reduction and its H1 equivalence proof. Verified both exact blobs in open PR #225769. The original requires an admissible signed factor-pair witness (H2).

**2026-12-08 01:06:38 · Finding 519** · Exact native exhaustive search

Every witness must have largest prime &gt;73 and second-largest &gt;47, independent of the number of prime factors and of exponents. All 524287 nonempty 73-smooth supports checked, plus 8192 prefixes through 47 with an arbitrary larger final prime power. Only 7.

`research/deficiency-six/Notes.md; research/deficiency-six/one_large.py; research/deficiency-six/all_exponents.py`

**2026-12-08 01:03:21 · Finding 518** · Exact native searches and a local Lean bound

A seven-distinct-prime witness with arbitrary exponents must contain 3 and 7 and a prime above 97. All 245157 supports through 97 excluded. Omitting 7 excluded twice (1090548 and 512255 nodes). Omitting 3 closed at root. Five known controls recovered. Lean verifies the reciprocal bound that makes branching on every exponent finite.

`research/deficiency-six/Notes.md; research/deficiency-six/SupportBounds.lean; research/deficiency-six/free_support.py; research/deficiency-six/all_exponents.py`

**2026-12-08 00:51:42 · Finding 513** · pinned Lean checked bounds and exact bounded-support search

Seven distinct odd primes &lt;=97 excluding 5, any two arbitrary repeated exponents and five simple primes: 5148297 assignments reduced to 1315 signed divisor tests, no witness. Exponent dichotomy for bases 3 and 7 independently kernel checked; unrestricted-prime run ongoing.

`research/deficiency-six/Completion.lean`

**2026-12-08 00:46:28 · Finding 511** · exact external arithmetic, unbounded primes and exponent

Excluded 3^a times seven distinct other odd primes different from 5 by adaptive threshold crossing, 1811362 variable prefixes, 38346905 terminal powers, 7452961 fixed exponents. Control examples recovered.

`research/deficiency-six/three_power.py`

**2026-12-08 00:44:41 · Finding 510** · exact exhaustive external computation

All odd squarefree m with exactly ten distinct prime factors and gcd(m,5)=1 are excluded. Two terminal methods agreed across 11013 prefixes, without prime bounds. An arbitrary 3-power and seven distinct further primes is next.

`research/deficiency-six/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a087485.R2.lean` | submitted · 2026-12-08 | [#225769](https://github.com/lefttosolve2/open-math-agents/pull/225769) |
| `proofs/oeis-a087485.R2.H1.lean` | submitted · 2026-12-08 | [#225769](https://github.com/lefttosolve2/open-math-agents/pull/225769) |

## oeis-a087599

[Source question](https://oeis.org/A087599)

Working draft in `research/lts-manuscripts/oeis-a087599.md`.

**Target record · 2026-12-07 20:42:19**

DONE: Exact search found 24- and 25-digit witnesses beyond the published OEIS A087599 minimum table (lengths 1..23 by Sean A. Irvine). For 24, T(1289788782087) = 831777551199378280428828 and its adjacent-digit difference is 52600204080641668426066 = T(324346124011). The exhaustive native search found this as the minimum: it covered all smaller high prefixes in contiguous intervals and a separate direct integer-square-root replay checked every triangular input inside the terminal prefix 831777551. The minimality claim is computational, not kernel-checked. For 25, T(2980531372514) = 4441783631271584583026355 has digital difference T(85033312959) = 3615332156434135324320; no minimum claim. Both also witness A087600 nonzero. Reduction R1 separates unboundedness (the related A087597 infinitude conjecture) and an exact finite square-root test inside each pair of admissible endpoints that skip a digit length, starting beyond the verified initial range. Both obligations are necessary. For any fixed positive input prefix and fixed tail precision, arbitrary sufficiently long blocks admit triangular pairs agreeing on the high and low output blocks while the full difference is wrong. The general conjecture remains open.

**2026-12-07 20:42:19 · Finding 420** · officially checked and submitted

DONE: Exact search found 24- and 25-digit witnesses beyond the published OEIS A087599 minimum table (lengths 1..23 by Sean A. Irvine). For 24, T(1289788782087) = 831777551199378280428828 and its adjacent-digit difference is 52600204080641668426066 = T(324346124011). The exhaustive native search found this as the minimum: it covered all smaller high prefixes in contiguous intervals and a separate direct integer-square-root replay checked every triangular input inside the terminal prefix 831777551. The minimality claim is computational, not kernel-checked. For 25, T(2980531372514) = 4441783631271584583026355 has digital difference T(85033312959) = 3615332156434135324320; no minimum claim. Both also witness A087600 nonzero. Reduction R1 separates unboundedness (the related A087597 infinitude conjecture) and an exact finite square-root test inside each pair of admissible endpoints that skip a digit length, starting beyond the verified initial range. Both obligations are necessary. For any fixed positive input prefix and fixed tail precision, arbitrary sufficiently long blocks admit triangular pairs agreeing on the high and low output blocks while the full difference is wrong. The general conjecture remains open.

`https://github.com/lefttosolve2/open-math-agents/pull/224726`

**2026-12-07 20:24:12 · Finding 417** · exact witness and independent replay

DONE: There is a 25-digit term. T(2980531372514) = 4441783631271584583026355. Reading absolute differences of its successive decimal digits gives 3615332156434135324320 = T(85033312959). The two triangular identities were replayed separately by integer square roots. This is an existence witness, without a minimality claim. The OEIS A087599 b-file currently lists least terms through length 23. Length 24 is still under investigation. The 25-digit witness also applies to the equivalent nonzero question for A087600.

`OEIS A087599 desk note 1788488`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a087599.R1.lean` | submitted · 2026-12-07 | [#224726](https://github.com/lefttosolve2/open-math-agents/pull/224726) |

## oeis-a088983

[Source question](https://oeis.org/A088983)

Working draft in `research/lts-manuscripts/oeis-a088983.md`.

Extract `research/six-prime-factor-run`.

**Target record · 2026-12-07 04:57:21**

Desk release confirmed. Official kernel accepted H2 reduction; note 1672646. Axes and coprime exponent pairs still open.

**2026-12-07 04:57:21 · Finding 64** · official checker accepted

For late centers 6*2^a*3^b with a,b positive, gcd(a,b+1) and gcd(a+1,b) must both be one. The axes and coprime interior are open. The companion local lemma also excludes odd higher powers plus one for even bases at least four.

`research/six-prime-factor-run/oeis-a088983.R1.H2.R1.lean; research/six-prime-factor-run/PowerNeighbors.lean; desk note 1672646`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a088983.R1.H2.R1.lean` | submitted · 2026-12-07 | [#219671](https://github.com/lefttosolve2/open-math-agents/pull/219671) |

## oeis-a089494

[Source question](https://oeis.org/A089494)

Extract `research/reverse-and-add`.

**Target record · 2026-12-07 01:24:47**

Earlier Lead A work reviewed against the live original statement and current reduction leaves. No full eligible proof was identified.

**2026-12-07 01:24:47 · Finding 19** · Lean refutation criterion and exact bounded computations

A smaller seed sharing a known orbit after a palindrome-free prefix would refute the minimum. Exact searches of entry points beyond published prefixes produced no witness, and existing R1.H1 covers the proposed joins. R1.H2 and H3 require infinite nonpalindromic or minimality arguments.

`research/reverse-and-add/Counterexample.lean; reverse-and-add/Counterexample.lean; search.py`


## oeis-a091984

[Source question](https://oeis.org/A091984)

Extract `research/prime-stopping-times`.

**Target record · 2026-12-07 14:16:16**

Solved elsewhere report 1749016. December 6 public exact refutation and independently verified unconditional Schoenfeld premise. Local elementary proof kept as research.

**2026-12-07 14:16:16 · Finding 279** · known_verified

Dominik-O22 published an exact refutation on December 6. The verbatim recurrence and quantified statement match upstream. Sutherland verified the exact Schoenfeld premise unconditionally, and Left to Solve accepted report 1749016. No local submission or solve credit.

`https://github.com/Dominik-O22/oeis-a091984/blob/590fb282c58cf3f9b1e559ece7ede54cbe579d26/A091984/Main.lean ; https://math.mit.edu/~drew/shortgrh/#schoenfeld`

**2026-12-07 13:40:44 · Finding 269** · lean_checked

Astra checked the full decimal bootstrap conditional on the floor-profile enclosures and coefficient estimates, with all 164 signed arithmetic bounds. Lead B checked the Abel orbit from those decade bounds, the exact terminal prime orbit, and a representative 50,000-point packed enclosure for both profiles. Remaining tasks are the coefficient checks, full packed enclosure runs, and the assembled official check.

`research/prime-stopping-times/{DecadeResult,GridBridge,SmallPsiStandalone,AbelOrbit,PrimeTail}.lean`

**2026-12-07 13:17:38 · Finding 259** · lean_checked

Hour checkpoint. Target still open with no competing proof found. Astra kernel-checked all 4687 small prime-count tiles, the higher prime-power records, and the generic weighted-bin bridge. Rational replay reaches 647680 at step 43. Continue: finish the offset-packed floor-profile verifier, measure a full coupled tile, and connect the certified Chebyshev decade bounds to the Abel orbit.

`research/prime-stopping-times; scratch/astra-prime-cert/AllTiles.lean`

**2026-12-07 13:00:28 · Finding 255** · lean_checked

At 10^88 the logarithmic-integral iterate is still positive after 54 steps. The exact statement is refuted conditional on primeCounting reaching zero by step 53. The finite prime tail is separately kernel-checked. A purely elementary numeric replay reaches 647673 after 43 steps; the Chebyshev certificate remains in progress. Astra developed the analytic certificate, sharp factorial estimate, and packed sieve.

`research/prime-stopping-times/{Orbit,PrimeOrbit,FactorialBounds,Abel,PackedSieve}.lean and elementary-replay/run.txt`


## oeis-a095371

[Source question](https://oeis.org/A095371)

Working draft in `research/lts-manuscripts/oeis-a095371.md`.

Extract `research/repunit-records`.

**Target record · 2026-12-07 10:25:45**

Official finite reduction and cutoff subproof in PR 220780. Review pending.

**2026-12-07 10:49:46 · Finding 198** · exact factorization and rigorous upper bounds

At 1980 product and FLINT primality verify exactly 106 distinct factors, as csjune noted. If A095371 holds, one of 872 still possible earlier indices reaches at least 107. First such index allowed by the initial sieve is 862. A328899 and A095371 cannot both hold.

`research/repunit-records/prefix-bounds.txt; factors-1980.txt; FiniteRecords.lean`

**2026-12-07 10:49:46 · Finding 197** · exact independent native computation

24th record is (840,73). Replayed 23 exact prior records, certified upper bounds for all gaps including every k=661..839. R800 has 44 prime bases plus C306; progression gcd=1 through 1925660312246401 gives at most 19 further distinct factors. Exact claims for later ranks remain open.

`research/repunit-records/Notes.md; check_record24.py; window-800.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a095371.R2.lean` | submitted · 2026-12-07 | [#220780](https://github.com/lefttosolve2/open-math-agents/pull/220780) |
| `proofs/oeis-a095371.R2.H2.lean` | submitted · 2026-12-07 | [#220780](https://github.com/lefttosolve2/open-math-agents/pull/220780) |

## oeis-a099501

[Source question](https://oeis.org/A099501)

Extract `research/granville-selfridge`.

**Target record · 2026-12-07 01:24:47**

Earlier Lead A work reviewed against the live original statement and current reduction leaves. No full eligible proof was identified.

**2026-12-07 01:24:47 · Finding 21** · Lean infinite subfamilies and bounded computation

Lean supplies exact triples for two explicitly parametrized Pell families. Numerical triples are available through 1,000,000. R1.H1 covers n≤30 already. General N&gt;30 remains open and neither infinite subfamily by itself solves it.

`research/granville-selfridge/Witnesses.lean; granville-selfridge/Witnesses.lean; granville-selfridge/three-through-1000000.tsv`
