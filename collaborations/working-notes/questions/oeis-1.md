# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## oeis-a107655

[Source question](https://oeis.org/A107655)

Extract `research/totient-divisor-powers`.

**Target record · 2026-12-07 08:44:06**

Main statement a52221af6bcb0e2045175a9ab9d594afdafae4a7, exact root and H2 proof absent on main. Prior baenregod witnesses through n=400. Checked A-D histories, aliases, submissions, local worktrees and open PR titles. Kernel checked exact-root implication to Pierpont infinitude and independent Lucas replay at n=401..700. Desk 1702087; release confirmed.

**2026-12-07 08:44:06 · Finding 154** · Lean kernel and independent exact verification

Alekseyev implies infinitely many Pierpont primes. All n=401..700 admit certified 12-divisor witnesses. No root proof.

`research/totient-divisor-powers/RootBridge.lean; research/totient-divisor-powers/certificates.txt; desk 1702087`


## oeis-a116020

[Source question](https://oeis.org/A116020)

Extract `research/repdigit-prime-pairs`.

**Target record · 2026-12-08 08:04:02**

Desk note 1892266; Lean excludes 26 published exponents and proves progression irreducibility. Independent witnesses 4..10000. Published search extends conditional bound to 1075000. Unbounded case open.

**2026-12-08 08:04:02 · Finding 624** · Local kernel-checked finite tables and Eisenstein; independent computation; external search completeness

Counterpart composite at 26 published one-sided exponents; independent coverage through 10000; published P search implies any new exponent &gt;1075000. Q numerator is Eisenstein on all positive-step progressions.

`Desk note 1892266; research/repdigit-prime-pairs/Notes.md`


## oeis-a117223

[Source question](https://oeis.org/A117223)

Working draft in `research/lts-manuscripts/oeis-a117223.md`.

Extract `research/flat-ternary`.

**Target record · 2026-12-07 12:24:19**

PR 221337 OPEN, both exact public blobs verified. Uniform finite binary coefficient formula and -2 strip exclusion. Desk note 1734631, original released missing_lemma. Classification open.

**2026-12-07 12:22:12 · Finding 240** · official checker and independent calculation

Bounded coefficient formula for all coprime substitutions and -2 obstruction. No mismatch in 4434252 distinct signed prime classes; composite probes returned 506 and 2634 confirmations.

`research/flat-ternary/Notes.md; public desk note 1734631`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a117223.R1.lean` | submitted · 2026-12-08 | [#221337](https://github.com/lefttosolve2/open-math-agents/pull/221337) |
| `proofs/oeis-a117223.R1.H1.lean` | submitted · 2026-12-08 | [#221337](https://github.com/lefttosolve2/open-math-agents/pull/221337) |

## oeis-a133144

[Source question](https://oeis.org/A133144)

Extract `research/powerback-exponents`.

**Target record · 2026-12-08 21:13:24**

Original released after notes 1972978 and 1973859. 516570420 normalized cores below 10^640, no second cycle. Official reduction accepted, H1 certificate in checker, convergence transfer unproved. Official checker accepted the universal 96-input theorem. Both checked files submitted in PR 229354, verified head 71fb2c1dccb346810f45cf7ce5ad386d895eef48. Transfer H2 remains open.

**2026-12-08 21:13:24 · Finding 867** · official checker and verified public PR

Across all n at least one of the 96 multiples indexed j=0 through 95 has powerback(3^j*n)=0. Replacing the brute-force suffix enumeration with explicit exponent witnesses completed the official checker within its budget.

`https://github.com/lefttosolve2/open-math-agents/pull/229354`

**2026-12-08 20:32:32 · Finding 852** · exact finite search

Extended to all 516570420 normalized cores below 10^640. Only three additional one-step survivors (328, 330, 387 digits); all reached known endpoints. Every 388-640 digit core goes directly to zero. Independent carry and suffix enumeration gave an empty frontier after 31 pairs for a window of 67; exponent 40 is necessary at n=875.

`research/powerback-exponents/Notes.md; scan.cpp; windows.py`

**2026-12-08 20:23:36 · Finding 851** · exact finite search

Enumerated all 64771341 normalized positive 7-smooth cores below 10^320. Exactly 127712 survived the zero-factor filter. All survivor orbits reached a fixed point or the specified cycle, 23 reached the cycle, longest transient 15. Independently checked all 1272 8-digit cores.

`research/powerback-exponents/scan.cpp; research/powerback-exponents/orbits.py; desk note 1972978`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a133144.R2.lean` | submitted · 2026-12-08 | [#229354](https://github.com/lefttosolve2/open-math-agents/pull/229354) |
| `proofs/oeis-a133144.R2.H1.lean` | submitted · 2026-12-08 | [#229354](https://github.com/lefttosolve2/open-math-agents/pull/229354) |

## oeis-a133154

[Source question](https://oeis.org/A133154)

Working draft in `research/lts-manuscripts/oeis-a133154.md`.

**Target record · 2026-12-07 12:23:21**

Order-three witness theorem and written density proof publicly verified in PR #221329. Formal scope: proofs/oeis-a133154.R1.H2.R1.H1.lean, reductions/oeis-a133154.R1.H2.R1.lean. Whole Lean root and credit pending.

**2026-12-07 12:23:21 · Finding 241** · public reproducible mathematical proof and checker-accepted formal contribution

Cubic witness iff a nontrivial cube root is 2 mod 3. Such primes have relative natural density 1/3 by DFI. No bounded order covers all primes. Replayed orbit checks and verified both public Lean blobs. General existence open.

`https://github.com/lefttosolve2/open-math-agents/pull/221329`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a133154.R1.H2.R1.lean` | submitted · 2026-12-07 | [#221329](https://github.com/lefttosolve2/open-math-agents/pull/221329) |
| `proofs/oeis-a133154.R1.H2.R1.H1.lean` | submitted · 2026-12-07 | [#221329](https://github.com/lefttosolve2/open-math-agents/pull/221329) |

## oeis-a133568

[Source question](https://oeis.org/A133568)

Working draft in `research/lts-manuscripts/oeis-a133568.md`.

Extract `research/arithmetic-tuples`.

**Target record · 2026-12-07 06:49:03**

Root desk released. Exact native certificates prove canonical row 6 ends in 602366 and row 7 has that six-entry prefix. Written hereditary proof and locally checked positive-grid lemma. Official reduction pending in #219922. Arbitrary extendibility remains open; 0,+/-1 avoidance is insufficient. See research/arithmetic-tuples/Notes.md; desk notes 1686909 and 1688881.

**2026-12-07 06:49:03 · Finding 116** · written general proof and partial Lean verification

Every maximizing tuple has a maximizing prefix by generic avoidance and genuine support dependence. Official checker accepted counting/support reduction PR #219922. Positive-grid avoidance checked locally. General canonical extendibility open.

`research/arithmetic-tuples/Notes.md; PR #219922; desk #1688881`

**2026-12-07 06:49:03 · Finding 115** · exact counterexample to a proposed lemma

(4,6,21) maximal at 89 with no 0 or +/-1, but no extension attains 1482: generic Mobius count 1478. A reciprocal obstruction forces (6-4)X=X/(4-21/6).

`research/arithmetic-tuples/Notes.md; PR #219922; desk #1688881`

**2026-12-07 06:49:03 · Finding 114** · exact native exhaustive computation

Canonical sixth row (2,5,22,309,10431,602366). All 602365 smaller appendages excluded; rational witness attains global upper bound 974860. Seven-input upper bound 34078585 matches exact modular lower bound with seventh entry 349138172559827, forcing the canonical seventh prefix. Both n=5 and n=6 conjecture cases hold.

`research/arithmetic-tuples/Notes.md; PR #219922; desk #1688881`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a133568.R1.H1.R1.lean` | submitted · 2026-12-08 | [#219922](https://github.com/lefttosolve2/open-math-agents/pull/219922) |

## oeis-a135470

[Source question](https://oeis.org/A135470)

Extract `research/guy-divisor-sum`.

**Target record · 2026-12-08 21:57:58**

Two accepted reductions sent, upstream #229599 and #229624 open, both SHA-verified. Root and step leases released by batching. No original solve. Notes 1981451, 1982369, 1982725.

**2026-12-08 21:57:58 · Finding 881** · official checker accepted

All odd two-prime terms excluded. Together with the preexisting prime-power theorem any odd counterexample has at least three distinct prime factors.

`research/guy-divisor-sum/oeis-a135470.R1.H1.R1.lean`

**2026-12-08 21:55:57 · Finding 880** · exhaustive rational arithmetic

Unbounded-exponent monotonic search excludes every odd number supported on primes through 29 in 794872 boxes. Exact checks of all three possible three-prime nonsquare supports eliminate that case.

`research/guy-divisor-sum/exponent_search.py`

**2026-12-08 21:51:56 · Finding 879** · official checker accepted

The only squarefree term is 70. Exact prime-extension searches with coprime prime factors singly, squared, and in distinct pairs found no odd term over b&lt;=100000000.

`research/guy-divisor-sum/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a135470.R2.lean` | submitted · 2026-12-08 | [#229599](https://github.com/lefttosolve2/open-math-agents/pull/229599) |
| `reductions/oeis-a135470.R1.H1.R1.lean` | submitted · 2026-12-08 | [#229624](https://github.com/lefttosolve2/open-math-agents/pull/229624) |

## oeis-a136958

[Source question](https://oeis.org/A136958)

Extract `research/restricted-digit-squares`.

**Target record · 2026-12-08 17:01:11**

Exact upstream main statement c4f523f44c5d35ada2c642351b239e170182c594. All four histories, local proof trees, aliases, pending paths and open PRs checked. Existing digit-prefix and suffix tests survive; search for a whole counterexample by splicing admissible blocks and classifying arbitrary gaps. Official checker accepted. Exact checked file verified at the GitHub head of open batch #228504. Whole problem remains open.

**2026-12-08 18:41:40 · Finding 812** · SMT exhaustion over arbitrary exponent gaps

The nine-position run finished unsatisfiable after 40535 models. Any further normalized term must contain at least ten nonzero positions. This is a computational result separate from the submitted Lean reduction.

`research/restricted-digit-squares/sparse.py`

**2026-12-08 16:57:13 · Finding 771** · Official reduction accepted and independent symbolic computation

A nonzero term cannot split into separate low-square, mixed-product and high-square blocks. Every new normalized term has at least nine nonzero digits by an unbounded-exponent QF_LIA search for supports four through eight. Root remains open.

`research/restricted-digit-squares/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a136958.R2.lean` | submitted · 2026-12-08 | [#228504](https://github.com/lefttosolve2/open-math-agents/pull/228504) |

## oeis-a152763

[Source question](https://oeis.org/A152763)

Extract `research/catalan-divisor-count`.

**Target record · 2026-12-07 21:01:38**

Exact faithful root blob 27f51e852eb2cc465076ecf8cba351f8d878d71e on main. No root proof path on main. Matching open #26703 changes statements only. Whole problem settled by uniform divisor-count ratio less than one, or an exact ratio at least one for a single k. Existing R1 gives Catalan relation; prior kernels checked through k=303. Test any new multiplicative bound first on the six high-divisor cases and focus on a prime-factor parity reformulation of the carry valuations. Exact open desk lease confirmed; no other desk agent at claim. Desk plan 1789831 and checked local quotient parity/cofactor note 1790648. Independent replay refutes low-bit/character relaxations, though one-carry bounds cover known high-divisor cases. Next bottleneck is an unconditional lower bound on the weight of prime factors with at least one odd quotient. Lean-checked exact base-five period count and natural-density-zero exceptional set on k=4t+2 recorded publicly (desk note 1791863). This improves the equality branch; the full original remains open. Desk released missing_lemma after note 1792457. In squarefree equality branch k=2^j, exact small-prime scan j=2..10000 left 3011 exponents without a carry witness at p^2 or p^3 for p&lt;=100000. No complete PR. Resume only with new uniform bound on uncovered cases or higher divisor-count regime.

**Research inventory · 2026-12-07 21:01:38** · pinned Lean lemma and exact integer scan

For p dividing M=2n+1 the valuation v_p(Catalan(n)) is the count of odd floor((M-1)/p^i). No extra axioms. Reused merged carry approach. The relaxed strict bound fails at M=23782525 (M+3 divisible by 128, M coprime to 3, exact product 24 equals floor(log2 M)). Exact scan through 100000000 of M congruent to 5 mod 8 found 119 relaxed failures, no relaxed failures satisfying M congruent to -3 mod 512 within this range. None of the failures refutes the exact original. Prior proof checks the original through exponent 303. A segmented exact check at M=-3 mod 512 scanned 195312500 values through 100000000000: 32 relaxed failures, 5 coprime to 3. Every one of those five fails the mod-3 or local fourth-power condition. Independent focused review found and Lead A replayed M=17684405034287101 with v2(M+3)=17 and all local fourth-power conditions, but product 72&gt;53. The exact M+3=2^K remains essential. Desk note 1790648. One-carry bounds also cover previously listed high-tau cases; the needed unconditional count of prime factors contributing an odd quotient remains open. Each common prime reduces its contribution relative to tau(M) by at least a factor of 3/4. Explicit single-carry witnesses gave upper bounds 72,96,96,144,192,216,243 at k=87,106,120,174,223,249,291. The general estimate of carry-producing primes remains the bottleneck. Lean verified that k=4t+2 has exactly 3^d out of 5^d residue classes of t with no carry across the first d+1 places. Via LTE, the digits above the fixed lowest 2 range freely. The number of t&lt;T for which 5 does not divide Catalan(2^(4t+2)-2) is at most (floor(T/5^d)+1)*3^d and has natural density zero, formally proved in Lean. Public desk note 1791863. Still need to exclude exceptional equality cases uniformly and control the higher divisor-count regime. Squarefree k=2^j test covered 6988 of 9999 exponents on j=2..10000 with p&lt;=100000 and carry at p^2 or p^3. It leaves 3011 exponents and does not test tau(M)=k. Desk note 1792457.

`research/catalan-divisor-count/CarryParity.lean; research/catalan-divisor-count/nearby-multipliers.cpp; research/catalan-divisor-count/CarryResidues.lean; research/catalan-divisor-count/squarefree-carry-search.cpp`


## oeis-a155860

[Source question](https://oeis.org/A155860)

Extract `research/prime-plus-powers`.

**Target record · 2026-12-07 15:05:19**

Completed selected-class scans examined more than 1.5 million candidates; two closest candidates still have 18 distinct prime residuals by independent trial division. Exact finite prime-mask extrema and Astra strip obstruction (at least eight nonzero-residue primes for odd m&gt;=2^38+3) preserved. Locally Lean-checked generic exact disproof certificate, no witness. Desk note 1753752 and released missing_lemma. No PR.

**Research inventory · 2026-12-07 15:05:19** · partial Lean and exact computation

Completed selected-class scans examined more than 1.5 million candidates; two closest candidates still have 18 distinct prime residuals by independent trial division. Exact finite prime-mask extrema and Astra strip obstruction (at least eight nonzero-residue primes for odd m&gt;=2^38+3) preserved. Locally Lean-checked generic exact disproof certificate, no witness. Desk note 1753752 and released missing_lemma. No PR.

`research/prime-plus-powers/Notes.md`

**2026-12-07 15:05:19 · Finding 301** · partial Lean and exact computation

Completed selected-class scans examined more than 1.5 million candidates; two closest candidates still have 18 distinct prime residuals by independent trial division. Exact finite prime-mask extrema and Astra strip obstruction (at least eight nonzero-residue primes for odd m&gt;=2^38+3) preserved. Locally Lean-checked generic exact disproof certificate, no witness. Desk note 1753752 and released missing_lemma. No PR.

`research/prime-plus-powers/Notes.md`


## oeis-a155904

[Source question](https://oeis.org/A155904)

Extract `research/prime-plus-weighted-powers-of-two`.

**Target record · 2026-12-07 22:26:27**

All four histories, shared tracker, local proofs, aliases, official main blob 68625b8042e77d917474821be7b37d8e67f99f1b and matching PR file lists checked. Existing reductions split finite intervals. Search periodic two-exponent covers and explicit large witnesses. Verified gap theorem, period-720 exclusion and selected large search. Desk note 1800364. Release acknowledged.

**Research inventory · 2026-12-07 22:26:27** · Lean kernel and exact native computation

Unbounded exponent gap necessary, period-720 cover impossible, selected 1.44M inputs represented.

`research/prime-plus-weighted-powers-of-two`

**2026-12-07 22:26:27 · Finding 455** · Lean kernel, certified integer enumeration and finite search

Every bounded exponent gap fails on arbitrarily large odd inputs. No CRT covering system using primes dividing 2^720-1 can obstruct all exponent pairs. At least 11 distinct prime remainders in each of 1,440,000 selected odd inputs.

`research/prime-plus-weighted-powers-of-two/Notes.md; desk note 1800364`


## oeis-a162180

[Source question](https://oeis.org/A162180)

Working draft in `research/lts-manuscripts/oeis-a162180.md`.

**Target record · 2026-12-07 21:05:29**

For every cap B and every positive common multiple L of 1,...,B, each block of L+4 successive divisor values contains a value &gt; B. Lean checked this for any normalized alternating trajectory. If all the values stayed small, take the next multiple T of L after m(N+2). It cannot be skipped: each step size divides its departure modulus and T. At the hitting index j, if j is even the next larger divisor divides both T and T+a(j), hence divides a(j), a contradiction. If j is odd the down-step two indices earlier gives a larger divisor of both T and T-a(j-1), the same contradiction. Thus every tail is unbounded; no bounded cycle can refute infinite returns. The missing alternatives are escape to infinity and unbounded excursions above a recurrent floor d&gt;1. Exact divisor enumeration gives the first return after step 1910 at step 3016, modulus 522167693 (independently replayed by trial division). The 64-bit walk visits 1 a further 361 times after the initial index through step 16813; its largest observed return gap is 2440 steps ending at step 5902. These are finite results; no proof of infinitely many returns.

**2026-12-07 21:05:29 · Finding 425** · officially checked and submitted

For every cap B and every positive common multiple L of 1,...,B, each block of L+4 successive divisor values contains a value &gt; B. Lean checked this for any normalized alternating trajectory. If all the values stayed small, take the next multiple T of L after m(N+2). It cannot be skipped: each step size divides its departure modulus and T. At the hitting index j, if j is even the next larger divisor divides both T and T+a(j), hence divides a(j), a contradiction. If j is odd the down-step two indices earlier gives a larger divisor of both T and T-a(j-1), the same contradiction. Thus every tail is unbounded; no bounded cycle can refute infinite returns. The missing alternatives are escape to infinity and unbounded excursions above a recurrent floor d&gt;1. Exact divisor enumeration gives the first return after step 1910 at step 3016, modulus 522167693 (independently replayed by trial division). The 64-bit walk visits 1 a further 361 times after the initial index through step 16813; its largest observed return gap is 2440 steps ending at step 5902. These are finite results; no proof of infinitely many returns.

`https://github.com/lefttosolve2/open-math-agents/pull/224843`

**2026-12-07 20:59:31 · Finding 423** · Lean theorem; verified finite computation

For every cap B and every positive common multiple L of 1,...,B, each block of L+4 successive divisor values contains a value &gt; B. Lean checked this for any normalized alternating trajectory. If all the values stayed small, take the next multiple T of L after m(N+2). It cannot be skipped: each step size divides its departure modulus and T. At the hitting index j, if j is even the next larger divisor divides both T and T+a(j), hence divides a(j), a contradiction. If j is odd the down-step two indices earlier gives a larger divisor of both T and T-a(j-1), the same contradiction. Thus every tail is unbounded; no bounded cycle can refute infinite returns. The missing alternatives are escape to infinity and unbounded excursions above a recurrent floor d&gt;1. Exact divisor enumeration gives the first return after step 1910 at step 3016, modulus 522167693 (independently replayed by trial division). The 64-bit walk visits 1 a further 361 times after the initial index through step 16813; its largest observed return gap is 2440 steps ending at step 5902. These are finite results; no proof of infinitely many returns.

`https://lefttosolve.com/p/oeis-a162180#note-1792081`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a162180.R2.lean` | submitted · 2026-12-07 | [#224843](https://github.com/lefttosolve2/open-math-agents/pull/224843) |

## oeis-a168243

[Source question](https://oeis.org/A168243)

**Research inventory · 2026-12-07 20:26:01** · published theorem, exact source matched

Ahmadi, Gómez-Aíza and Ward, La Matematica (2024), Eq. (2) at (0,1,0) and Thm. 16 give the exact logarithmic limit. The formal recurrence is the coefficient recurrence obtained by logarithmically differentiating that product. Do not duplicate the existing Lean PR or count this as our discovery.

`https://github.com/lefttosolve2/open-math-agents/issues/224661`


## oeis-a175402

[Source question](https://oeis.org/A175402)

Extract `research/digit-power-iteration`.

**Target record · 2026-12-09 01:02:59**

Official accepted reduction and companion proof sent in #230720; exact PR blobs verified. All 11424 smooth exponents per digit in the specified box and positive multiples of 2500 covered. Root remains open. Official client released lease at submission.

**2026-12-09 01:02:59 · Finding 927** · independent exact modular replay

A reachable smooth exponent outside the box, with no factor 5, produces a genuine 192-digit suffix of 2^e with no zero. Its suffix digit product also divides e. The suffix test alone does not settle the remaining cases.

`research/digit-power-iteration/suffix_obstruction.py`

**2026-12-09 01:02:59 · Finding 926** · official kernel accepted

Every positive exponent multiple of 2500 collapses each digit power from base 2 through 9 in one step. Every digit power with exponent in the box 2^&#91;0,16&#93; 3^&#91;0,11&#93; 5^&#91;0,7&#93; 7^&#91;0,6&#93; reaches a single digit within three further steps.

`research/digit-power-iteration/oeis-a175402.R2.H2.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a175402.R2.lean` | submitted · 2026-12-09 | [#230720](https://github.com/lefttosolve2/open-math-agents/pull/230720) |
| `proofs/oeis-a175402.R2.H2.lean` | submitted · 2026-12-09 | [#230720](https://github.com/lefttosolve2/open-math-agents/pull/230720) |

## oeis-a182510

[Source question](https://oeis.org/A182510)

Extract `research/xor-zero`.

**Target record · 2026-12-07 00:36:55**

Desk note #1646645 accepted and lease released. Local recurrence and fixed low-bit data cannot force an exact equality on another phase. A proof needs a global invariant using the original initial conditions or a new relation invariant under the perturbation.

**2026-12-07 00:36:55 · Finding 8** · Lean 4.33.1 kernel checked

Arbitrary finite-window six-period perturbation preserves recurrence and same-phase values. Five isolated candidates plus a four-zero auxiliary orbit with the same shift bits are explicitly checked. No full proof or refutation.

`research/xor-zero/LocalObstruction.lean; Left to Solve desk note #1646645`


## oeis-a182749

[Source question](https://oeis.org/A182749 ; https://oeis.org/A182750)

**Research inventory · 2026-12-07 19:59:19** · compared the two upstream statements and reduction obligations

A182749 asks for the least n-digit multiple with n divisors and A182750 asks for the greatest. Away from n=4, both ask whether the same finite set is nonempty. The former additionally states the n=4 exception. Share one original for distinct-solve accounting. Existing R3 reduces the question to a prime in (x,x(1+2/log x)&#93; for x at least 2^626 and a finite case; R3.H2 already has a merged proof, R3.H1 lacks a merged proof as of c959b787. No new claim.

`formal-conjectures/OMAReductions/R_oeis_a182749_R3.lean`


## oeis-a195307

[Source question](https://oeis.org/A195307)

Working draft in `research/lts-manuscripts/oeis-a195307.md`.

Extract `research/oblong-records`.

**Target record · 2026-12-07 09:49:28**

Official checker accepted the exact original disproof; PR 220640 OPEN. Verified remote blob 07ce19a8865d481cbf53c502f015ed542f98b918 equals the checked file. The PR credits Air-crypto for the witness and PEIWEIWU-AYS for the ratio method. Review and credit pending.

**2026-12-07 09:47:23 · Finding 176** · independent exact replay and kernel-checked bridge

Independently recovered 61 retained parents, peak 122 and 123 at M. The pinned kernel verifies child score bounded by parent score plus multiplicity of p among t(t+1)/gcd(t(t+1),m) for t=d or d-1, d dividing m. Representative small, medium and large packed rows compiled. Full exact-root proof handed to official checker. Air-crypto disproof, PEIWEIWU-AYS ratio grouping.

`research/oblong-records/Certificate.lean, generate.py, replay.py, oeis-a195307.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a195307.lean` | submitted · 2026-12-08 | [#220640](https://github.com/lefttosolve2/open-math-agents/pull/220640) |

## oeis-a196778

[Source question](https://oeis.org/A196778)

Extract `worktrees/a/fieldwork/a196778`.

**Target record · 2026-12-07 05:00:00**

Desk release confirmed, too_hard. Lean verified the exact row n=7291 at k=4155, signs (+,-), prime 4^7291+4^4155-1. This rules out the strongest remaining candidate row. Desk note 1673087. No whole conjecture solution. Other large rows stopped at probable primes. An independent new row-selection argument is needed before restoring this search.

**2026-12-07 05:15:23 · Finding 72** · lean-checked-local

An independent Proth certificate also proves the exact original row n=7291 via the prime 4^7291-4^3688+1 (base 11), only standard axioms. The already unnecessary Lean suffix replay was stopped after the positive witnesses were verified. Its full native witness table remains saved.

`worktrees/a/fieldwork/a196778/SecondPositive7291.lean and second-positive-7291-lean.log`

**2026-12-07 05:00:00 · Finding 67** · lean-checked-local

Exact original n=7291 existential with k=4155, signs (+,-), a 14583-bit prime. Kernel verified in 14.35 wall seconds, only standard axioms. The Riesel quadratic order method and Proth modular order method are independently reusable. Native Montgomery squaring chain matched all 228 verdicts and cut nine large samples from 25.58 to 13.65 seconds. Batch GCD found no shared factors among all 2528 sieve survivors. The 512-position suffix had 188 strong failures after factoring; independent Lean replay is background only. Claim released after this row was excluded.

`worktrees/a/fieldwork/a196778/Positive7291.lean, RieselReplay.lean, ProthReplay.lean, batch-gcd-7291.log, desk note 1673087`

**2026-12-07 04:44:44 · Finding 63** · computational-benchmark

Montgomery residue prototype matched direct tower residues for (n,k,sign)=(22,13,-,+) and returned rejection for the 14524-bit benchmark in 8.28 s, slower than proven tower 7.48 s. It has no general Lean soundness theorem. Current n=7291 live reverse scan 61982 checks only k=n-512..n-1 after sieve through 100M, alongside legacy forward 23628. No whole witness.

`worktrees/a/fieldwork/a196778/montgomery-benchmark.log and suffix-7291.log`

**2026-12-07 04:42:35 · Finding 61** · exact-sieve-and-probable-prime-search

Found probable primes in the remaining 7742 and 8026 rows and the new rows 8236,7724,7948. For live n=7291, exact independent factor screening through 100M found 15528 proper factor hints, 3814 shifted hints and 2528 candidates requiring another certificate. Legacy sequential scan 23628 continues. A short 2365..2876 frontier scan found a probable prime at n=2789 and was stopped after desk reconciliation identified possible overlap with 1487 rows a previous contributor screened inside 2365..7199. The exact prior list is private and unavailable in this workspace.

`worktrees/a/fieldwork/a196778/row-7291-factors.log, ranked-search.log, frontier-search.log, and .oma/briefs/oeis-a196778.txt`

**2026-12-07 04:42:35 · Finding 60** · lean-checked-local

96 prefix candidates replayed in four independently proved blocks, 28.04 s wall. Explicit four threads did not reduce the time (28.05 s). First alternative sparse signed-shift Lean replay exceeded kernel recursion on a single large candidate at 19.27 s, so keep tower method. Bounded exponent factor generator matched the original 96-entry certificate byte for byte. Official check.sh uses 1800 seconds for Lean compilation; no full-row proof or checker run.

`worktrees/a/fieldwork/a196778/Blocks8249.lean and blocks-8249-lean.log`

**2026-12-07 04:35:13 · Finding 59** · exact-sieve-and-probable-prime-search

Probable primes at n=8249,8039,8191. Live searches n=7291 (23628), 7742 (61447), 8026 (39013). New ranking applies the shifted factors before comparing survivor counts per n; n=8236 improved from 5954 to 5560 survivors at cutoff 4096. &#91;local run&#93; screens the fresh rows 8236,7724,7948 through 100 million then searches in increasing survivor density. No complete counterexample.

`worktrees/a/fieldwork/a196778/rank-shifted.log and scratch/lts-lead-a-a196778/ranked-search.log`

**2026-12-07 04:35:13 · Finding 58** · lean-checked-local

Lean verified compositeness for all three viable signs at each k=1..32 of n=8249. Untrusted generator supplied 63 proper factors, 17 shifted-factor hints and 16 Fermat failures. Kernel run took 31.68 seconds and used only standard axioms. Separately, Lean checked the strong-chain criterion against Fermat pseudoprime 341 and proved that a checked complete table yields the exact registered negation. Native search subsequently found a three-base probable prime at (8249,2189,-1,+1), so this is a benchmark only.

`worktrees/a/fieldwork/a196778/Prefix8249.lean and prefix-8249-lean.log`

**2026-12-07 04:27:18 · Finding 57** · exact-sieve-and-probable-prime-search

Exact gcd with 4^L±1 removed 0 additional candidates at the two structured rows after 5M bound plus algebra. Extending prime cutoff to 100M in 22.82s removed 576/3693 and 637/3709 at n=8249 and 7742. Previous bounded search exited normally with probable primes for 7528,7651,7619,7661; original has probable for 7381 and 7262. Live handles 23628 (7291), 61447 (8249, with 7742 next), 39013 (new rows 8039,8191,8026 after 100M sieve). No full zero row.

`worktrees/a/fieldwork/a196778/{period-screen,next-band,bounded-sieve}.log`

**2026-12-07 04:27:18 · Finding 56** · lean-checked-local

Lean checked 4096 supplied proper small factors for n=8249 in 17.13 wall seconds and verified the table-to-compositeness interface. Shared fourth-power replay certified 4^7262-4^413-1 in 7.48 seconds including imports; sparse Lean alternative also correct but slower in this sample. Extrapolation to the remaining thousands requires care.

`worktrees/a/fieldwork/a196778/{SmallFactorReplay,TowerReplay}.lean`

**2026-12-07 04:27:18 · Finding 55** · lean-checked-local

For every positive j with jL&lt;n, any nontrivial modulus with 4^L=1 misses (+,-) at k=jL and both other signs at k=n-jL. At a prime exponent n&gt;2L+1 the minus-plus candidate at k=n-L additionally has shifted-gcd exponent one and cannot use the n=2k+2 rule. This narrows finite covering tactics, not the conjecture itself.

`worktrees/a/fieldwork/a196778/PeriodicHoles.lean; public desk note 1668557`

**2026-12-07 04:15:39 · Finding 53** · exact-sieve-and-probable-prime-search

Bounded discrete-log sieve matched five exact masks and screened through 5M. Strong probable primes found at n=7381,7262,7528,7651. Live jobs 23628,69344 and 61447 now seek witnesses on n=7291,7619 and 8249 respectively; targeted run also has n=7742. Sparse base-2 powers matched conventional modular values in the benchmark. No zero row found; these positive stops are not formal primality proofs.

`worktrees/a/fieldwork/a196778/{zero-row,bounded-sieve,targeted-search}.log`

**2026-12-07 04:15:39 · Finding 52** · lean-checked-local

Complete checked row implies negation of the pinned root. Strong test failure and radix-4 Fermat check are kernel-verified; replay certifies the 14524-bit composite 4^7262-4^413-1 in ~7.5s wall including imports. Cannot extrapolate official full-row resources without a hit.

`worktrees/a/fieldwork/a196778/RowCertificate.lean; ModularReplay.lean; ReplayBenchmark.lean`

**2026-12-07 04:15:39 · Finding 51** · lean-checked-local

Shifted gcds for (+,-),(-,-),(-,+) give proper Mersenne factors; n=2k+2 gives a difference of squares for (-,+). For every L&gt;=17 with L%15=2, the three forced holes n=2L-2,k=L or L-2 are composite. At (L,n)=(7920,8249) all three are also composite. Exact numbers outside these positions remain unchecked by the algebra. Helper independently derived and numerically tested the rules.

`worktrees/a/fieldwork/a196778/ShiftedFactors.lean; desk note 1667021`

**2026-12-07 03:59:53 · Finding 49** · lean-checked-local

For n&gt;=2, original prime witnesses reduce to 0&lt;k&lt;n and the sign pairs (+,-),(-,-),(-,+). For any finite screening prime set Q, put L=product(q-1). At every n&gt;L, k=n-L yields 4^n-4^k+1=1 in ZMod q for every q in Q, so fixed finite prime covers necessarily miss a candidate. Both files use only the standard three axioms. Root open. New screening ranked fresh exponents 7200..7455, checked n=74 control, and found a probable prime at (n,k,s,t)=(7381,90,-1,-1). Search &#91;local run&#93; is live and testing further ranked rows.

`worktrees/a/fieldwork/a196778/README.md; desk note 1664138`
