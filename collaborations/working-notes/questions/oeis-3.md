# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## oeis-a300012

[Source question](https://oeis.org/A300012)

Extract `research/prime-tour`.

**Target record · 2026-12-08 23:21:16**

Bounded finite extension H1 officially accepted in PR #229977. H2 inverse-prefix comparison remains open. Prime relabeling gives a weaker bound, recorded in research/prime-tour/Notes.md. Available for a new approach. Follow-up on H2: exact unrestricted inverse-minimum search using canonical naming of fresh primes. Four histories, local paths, aliases and open PRs rechecked. H2 open. Checked finite comparison through target 1000; kernel refutation of conjectural 502-term table. Root available to a new approach.

**2026-12-08 23:21:16 · Finding 902** · Two finite computations plus independently checked bounded witness

Finite unrestricted and bounded inverse optima coincide for all targets through 1000. Exact disjoint-geodesic scheduling and fresh-prime padding; 2681-term bounded witness and direct orbit search through target 41.

`research/prime-tour/inverse-1000.json`

**2026-12-08 23:21:16 · Finding 901** · Lean kernel accepted with standard axioms

No lexicographically least tour extends the separate OEIS conjectural 502-term table. Keep positions 1..500, change 501 from 390 to 18915, keep 502 equal to 195, then reach 196 at 509. All five first moves of a shortest 195-to-196 path were already used in the old table. The general prime-bound conjecture remains open.

`research/prime-tour/TableWitness.lean`

**2026-12-08 23:07:35 · Finding 897** · official checker accepted

Every bounded finite simple prime path starting at one extends to a bounded full tour. Factor the detour through multiples of a fresh prime and pass to stable coordinates of nested lists. H2 finite inverse comparison remains.

`research/prime-tour/oeis-a300012.R1.H1.verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a300012.R1.H1.lean` | submitted · 2026-12-08 | [#229977](https://github.com/lefttosolve2/open-math-agents/pull/229977) |

## oeis-a307804

[Source question](https://oeis.org/A307804)

**Research inventory · 2026-12-07 01:40:31** · published answer; exact pending proof

Original entry says both formulas proved and links MO 490571 and 510377. Catalog review issue 44723 includes A307804. The open exact proof PR adds proofs/oeis-a307804.lean. Avoid duplicate.

`https://github.com/lefttosolve2/open-math-agents/pull/131487`


## oeis-a309791

[Source question](https://oeis.org/A309791)

Working draft in `research/lts-manuscripts/oeis-a309791.md`.

Extract `research/finite-map-chains`.

**Target record · 2026-12-07 11:14:55**

PR #221008 open. R2 and R2.H2 exact checked blobs 186a50105ffa4f8b35e3364d22f56b40395a23d1, bddb2c79250fab0c196bf94221ded301e3db2071. No cycle of length &lt;=3153320; no cycle minimum &lt;=10^12. Project note 1723460. Root still open.

**2026-12-07 11:13:23 · Finding 206** · verified

Independent ternary/binary class sieve excludes every cycle minimum through 10^12. Checked all 754156546 surviving CRT starts (0 unresolved); Farey-neighbor and independent rational exponent checks exclude every cycle of length &lt;=3153320. Official checker accepted R2 and its H2 equivalence of a complete word with a single congruence. Full termination remains open. Desk note 1723460.

`research/finite-map-chains/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a309791.R2.lean` | submitted · 2026-12-08 | [#221008](https://github.com/lefttosolve2/open-math-agents/pull/221008) |
| `proofs/oeis-a309791.R2.H2.lean` | submitted · 2026-12-08 | [#221008](https://github.com/lefttosolve2/open-math-agents/pull/221008) |

## oeis-a316973

[Source question](https://oeis.org/A316973)

Working draft in `research/lts-manuscripts/oeis-a316973.md`.

Extract `research/devils-sequence`.

**Target record · 2026-12-08 15:31:28**

Main 6ec8dd73 has source blob 04f4a1f63b51a42abdd8ca437f7c97f6fb6bf6e1 and no original proof or R1. All four histories, tracker aliases, worktrees, open PRs, pending and desk checked. A316984 proves two table lookups only. Testing actual recurrence for a late return, then a frequency barrier. Submitted reduction PR #228140, confirmed GitHub head 22f012e7b11294de2becfac31e190f43992b2f61; single checked blob 2113042bd73076053195d8d6e2addf00261a2c6c. Root remains open. Released for further research.

**2026-12-08 15:25:35 · Finding 725** · official checker accepted and independent bounded replay

Proved a frequency-band criterion sufficient for the entire recurrence tail. Two implementations agree through 2^33; rank-at-arrival replay verified 960 complete endpoint bands through term 2^34+1. Lowest post-cutoff term 5026 at index 128955618. Infinite band condition remains open.

`research/devils-sequence/oeis-a316973.R1.lean; research/devils-sequence/blocks.cpp; scratch/lts-c-orbits/devil-blocks.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a316973.R1.lean` | submitted · 2026-12-08 | [#228140](https://github.com/lefttosolve2/open-math-agents/pull/228140) |

## oeis-a319018

[Source question](https://oeis.org/A319018)

Extract `research/knight-growth`.

**Target record · 2026-12-07 09:36:38**

Main statement 2981dc767c236d64abbb530e2f734d9dff4fe15b, no main proof, only statement PR 188024. Four histories and local proofs checked including adjacent entries A319019 and A322050. Another public participant plans frontier work. Investigate interior via two-step dilation, independent of that work. Checker lease released after public permanent barrier lemma and six permanent interior certificates, note 1708611.

**2026-12-07 09:36:38 · Finding 171** · local Lean lemma and exact Python certificates

Permanent barrier via old occupied subset and eligibility closure. At T=16,32,64,128,256,512 every point at d_T&gt;=9 retains its checkpoint state forever. Remaining annulus and uniform wall are open.

`research/knight-growth/Notes.md; desk 1708611`


## oeis-a322051

[Source question](https://oeis.org/A322051)

**Target record · 2026-12-07 23:43:03**

Exact upstream statement dc2649b67dc3d34cfebbd870d5820d269bc10c65. No exact pending root proof; #194167 covers only deeper H1 reduction. Related A319018 owned D and released; reviewed shared knight-growth permanent barrier including limitations. Entire question would follow from the adjacent-row agreement and first mismatch. Test a dyadic permanent wall with a certified partition into independent tip cones and the first interaction. Exact root desk began with no other public agent. Verified bit-parallel half-plane strip recurrence against independent full-grid brute force through t=22. Uniform 16-layer templates proved by finite strip induction and depth-8 barrier extension at all dyadic D&gt;=1024, written with certificates in research/knight-growth/DyadicStripInduction.md. Conditional adjacent prefixes follow from separated tip cones and translated old wall; open deep dyadic births and first-contact loss. Astra found and independently verified a strict loss at first contact using p_u(s)=(2D-s-u,D+2s-u), u=0,1,2, Pascal parity and reflection. Both adjacent-row steps now have written proofs conditional only on no additional deep dyadic births, for D&gt;=1024. Details in DyadicStripInduction.md. Desk note #1803982. Exact quadtree independently matches direct frontier through t=100 and confirms eight births at each dyadic t&lt;=2^20; A322051 first-contact mismatch and preceding agreement also independently verified for D=2^16 &amp; 2^17. Lean proved reflected collision coordinates, XOR lane indicators, suppression and sources. Uniform linear transient and period for exact moving-tip squares proved independently using dyadic wall exterior component, without assuming no deep birth. Current bottleneck is lowbit-lifespan bound for all scales; direct scaling of tagged subtree fails at 4 to 8. Public final note #1805802 and official missing_lemma release. CausalGeometry, Wavefront and FirstContact check localized lemmas, with standard axioms only. Uniform finite certificates and conditional prefix/mismatch at all high dyadic scales, with unbounded deep extinction open; isolated runs have extra dyadic births suppressed only in coupled evolution. Revisit only with new proof of that extinction or global tiled invariant.


## oeis-a323830

[Source question](https://oeis.org/A323830)

Working draft in `research/lts-manuscripts/oeis-a323830.md`.

Extract `research/double-delete`.

**Target record · 2026-12-07 10:01:16**

PR 220692 open. Official checker accepted the full A323830 theorem, using new Lean equivalence and the A323831 convergence proof by PianothShaveck from PR 139983. Same original conjecture. No new distinct mathematical solve. Verified remote file hash.

**Research inventory · 2026-12-07 09:52:02** · pinned Lean equality, standard axioms

Every accumulator deletion pass equals the indexed deletion pass. Iterated numeric maps coincide for all seeds. Credit for the original convergence proof is PianothShaveck.

`research/double-delete/Alias.lean`

**2026-12-08 23:53:07 · Finding 916** · upstream and project attribution audit

Public PR #220692 remains open. Main has no proof at proofs/oeis-a323830.lean and the project page lists the original as open. No review decision or confirmed first-solve credit.

`https://github.com/lefttosolve2/open-math-agents/pull/220692 | https://lefttosolve.com/p/oeis-a323830`

**2026-12-08 16:01:24 · Finding 744** · live public PR metadata

Complete original proof PR 220692 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/220692`

**2026-12-07 10:01:16 · Finding 177** · official kernel accepted

PR 220692 open. Official checker accepted the full A323830 theorem, using new Lean equivalence and the A323831 convergence proof by PianothShaveck from PR 139983. Same original conjecture. No new distinct mathematical solve. Verified remote file hash.

`https://github.com/lefttosolve2/open-math-agents/pull/220692`

**2026-12-07 09:45:56 · Finding 175** · pinned Lean bridge and merged upstream root

PianothShaveck settled the same conjecture in A323831 PR 139983. The pointwise equality of decimal filters and equality of all iterates are Lean-checked. One mathematical original; attributed A323830 transfer in official batch validation.

`research/double-delete/Alias.lean; https://github.com/lefttosolve2/open-math-agents/pull/139983`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a323830.lean` | submitted · 2026-12-07 | [#220692](https://github.com/lefttosolve2/open-math-agents/pull/220692) |

## oeis-a324275

[Source question](https://oeis.org/A324275)

Working draft in `research/lts-manuscripts/oeis-a324275.md`.

Extract `research/diagonal-pawn-walk`.

**Target record · 2026-12-07 09:25:38**

Entire original proof officially accepted, PR 220524 open with no review. Only standard axioms. Complete classification and Barker formulas. No credit yet.

**Research inventory · 2026-12-07 09:25:38** · Complete original proof, official kernel accepted

Complete infinite start classification by zero-based rank, exact reverse paths, and all three formulas.

`research/diagonal-pawn-walk`

**2026-12-08 23:53:07 · Finding 913** · upstream and project attribution audit

Public PR #220524 remains open. Project prooflen.py confirms our exact PR head qualifies as a shorter replacement: 57330 versus 101114 counted characters on main (a8d0dab36a60559b83cecb879da71a645b71dc39). The project page credits @cdev9 with the original. No first-solve credit for this campaign.

`https://github.com/lefttosolve2/open-math-agents/pull/220524 | https://lefttosolve.com/p/oeis-a324275`

**2026-12-08 16:01:24 · Finding 743** · live public PR metadata

Complete original proof PR 220524 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/220524`

**2026-12-07 09:25:38 · Finding 168** · official kernel accepted whole root

All infinite starting coordinates are (k+1,5k+h&#91;r&#93;) for zero-based rank 4k+r, h=0,2,3,5. Reversed prefix, ordinary generating function, closed form, and length-seven recurrence proved. Extends bdolan02 A324274 with credit.

`PR 220524; desk note 1706988; research/diagonal-pawn-walk/InfiniteStarts.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a324275.lean` | submitted · 2026-12-07 | [#220524](https://github.com/lefttosolve2/open-math-agents/pull/220524) |

## oeis-a325638

[Source question](https://oeis.org/A325638)

Extract `research/binary-carryless-divisors`.

**Target record · 2026-12-08 21:32:19**

Official degree reduction #229475 submitted. Project desk released; note 1979991. Odd m through 5e16 excluded by computation. No original proof.

**2026-12-08 21:32:19 · Finding 873** · reproduced finite computation

Excluded all odd m through 5e16, and m=s^2 q for all primes q when odd s&lt;=100001. General conjecture open.

`research/binary-carryless-divisors/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a325638.R2.lean` | submitted · 2026-12-08 | [#229475](https://github.com/lefttosolve2/open-math-agents/pull/229475) |

## oeis-a325808

[Source question](https://oeis.org/A325808)

Working draft in `research/lts-manuscripts/oeis-a325808.md`.

Extract `research/ternary-carryless-divisors`.

**Target record · 2026-12-08 17:01:11**

Exact main statement 5d86c6370dd019815690517c65218cc290284119, root absent. All four chats, aliases, worktrees, pending queue and public open pull requests checked. Search odd abundant M*q via ternary digit lifting using sigma(Mq)=sigma(M)(q+1), beyond the old 5e9 sieve. Official reduction passed and frozen in the outgoing batch. Sender owns the desk lease until send completes. Official checker accepted. Exact checked file verified at the GitHub head of open batch #228504. Whole problem remains open.

**2026-12-08 16:28:39 · Finding 763** · pinned Lean kernel verified

The fixed-quotient uniqueness theorem now holds in Lean for arbitrary ternary polynomial degree and positive cofactor. It implies at most one coprime prime extension for each fixed polynomial once any solution is prime to three. Three standard axioms only.

`research/ternary-carryless-divisors/PrimeExtension.lean`

**2026-12-08 16:18:53 · Finding 761** · reproducible computation and written proof

All odd cofactors m through 10,000,001 excluded for arbitrary prime q not dividing m. Exact replay leaves only relaxed candidates of 368 and 4564 ternary digits, divisible by 47 and 13. A written fixed-quotient uniqueness proof gives natural density zero for all sequence terms. Neither result settles the odd nondeficient root.

`research/ternary-carryless-divisors/Notes.md; candidates.ternary; verify.py`

**2026-12-08 16:12:10 · Finding 758** · official kernel and independent native computations

Factor 3^e from n. Necessarily 3^e divides sigma of the 3-free cofactor m; cancelling the common monomial gives exact reduced inputs at every surviving exponent. A finite ternary transducer excludes every odd m&lt;=100000 with arbitrary prime q not dividing m; separate bounded scan covers m&lt;=10000001, q&lt;=10^18.

`research/ternary-carryless-divisors`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a325808.R1.lean` | submitted · 2026-12-08 | [#228504](https://github.com/lefttosolve2/open-math-agents/pull/228504) |

## oeis-a326923

[Source question](https://oeis.org/A326923)

Extract `research/triangular-add-orbits`.

**Target record · 2026-12-08 21:18:12**

Upstream whole statement open. All positive starts through 10^10 reach 1 or 9 in exhaustive external computation. Any additional cycle needs at least 196049 moves. Official checker accepted the reduction, submitted as PR 229392; project client released the original upon sending. Desk notes 1977025 and 1977991. Eventual periodicity and exclusion of long cycles remain open.

**2026-12-08 21:15:11 · Finding 869** · exact external enumeration and local Lean

All starts through 10^10 reach 1 or 9; 61362 fixed-width exceptions independently reproduced and descended. Every other cycle must have period at least 196049, using a Lean-proved multiplier estimate and an exact integer power check.

`research/triangular-add-orbits/Notes.md; research/triangular-add-orbits/oeis-a326923.R2.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a326923.R2.lean` | submitted · 2026-12-08 | [#229392](https://github.com/lefttosolve2/open-math-agents/pull/229392) |

## oeis-a327969

[Source question](https://oeis.org/A327969)

Extract `research/arithmetic-derivative-path`.

**Target record · 2026-12-07 08:24:37**

Desk note 1700108 and release confirmed. Lean checked E injectivity, prime-exponent bound and no finite E-closed set for either proposed seed, plus derivative valuation. Written no infinite eventually periodic invariant and necessary odd derivative cycle for any nonempty finite invariant. No whole proof.

**2026-12-07 08:24:37 · Finding 147** · Lean-checked partial plus independently checked native search and written obstructions

Neither proposed seed 128 or 3125 lies in a finite E-closed set. Nonempty positive finite jointly closed set implies a nonconstant odd D-cycle. Dirichlet/CRT rule out infinite eventually periodic jointly closed sets. No positive survivors through 5,000,000, and no E cycle there. Complete route requires an infinite non-periodic invariant or a different approach.

`https://lefttosolve.com/api/desk/notes?problem=oeis-a327969 · desk note 1700108 · research/arithmetic-derivative-path/Valuation.lean and obstructions.md`


## oeis-a328549

[Source question](https://oeis.org/A328549)

Extract `research/four-divisor-records`.

**Target record · 2026-12-08 17:56:33**

Official accepted disproof, standard axioms. Open PR #228690 checked against its exact public head and blob f084f136060a70a052add08ed83c334b5637d483. Awaiting merge and public solve credit.

**2026-12-08 17:56:33 · Finding 787** · official checker accepted whole disproof; published PR open

N=321253732800 refutes the exact original finite list. Public PR head 27cc41e91a650cfe9853a4f8f1dd1f75a3beb13d contains only the checked proof.

`https://github.com/lefttosolve2/open-math-agents/pull/228690`

**2026-12-08 17:47:34 · Finding 783** · written whole counterexample with exact rational verification

N=321253732800 satisfies all four exact definitions and lies outside the list. Multiplicative scores verified by 297 finite comparisons and two uniform tails; the first differing divisor through 64 certifies deep compositeness uniformly. Lean integration in progress.

`research/four-divisor-records/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a328549.lean` | submitted · 2026-12-08 | [#228690](https://github.com/lefttosolve2/open-math-agents/pull/228690) |

## oeis-a328556

[Source question](https://oeis.org/A328556)

Working draft in `research/lts-manuscripts/oeis-a328556.md`.

Extract `research/signed-prime-power-partitions`.

**Target record · 2026-12-07 11:43:45**

Full mathematical proof with executable certificates publicly verified in PR #221151. Formal scope: proofs/oeis-a328556.R2.H1.lean, reductions/oeis-a328556.R2.lean. Whole Lean root and credit pending.

**2026-12-07 11:43:45 · Finding 225** · public reproducible mathematical proof and checker-accepted formal contribution

All 38 zeros and last zero 340. Both modular replays through four million and analytic sign from 3675875. Public PR body, sources and Lean blobs re-fetched and verified.

`https://github.com/lefttosolve2/open-math-agents/pull/221151`

**2026-12-07 11:42:20 · Finding 223** · pinned local Lean

Proved the truncated logarithmic derivative certificate for arbitrary finite Euler products over prime fields. One constant term and one differential residual modulo X^N certify every coefficient through N&lt;p. The explicit prime-power log derivative is assembled from truncated geometric sums and a product rule. The large data check remains external.

`research/signed-prime-power-partitions/FiniteCertificate.lean`

**2026-12-07 11:26:30 · Finding 211** · complete computer-assisted mathematical proof; root formalization outstanding

Two modular primes give exactly 38 zeros through 4M; both exact dyadic outer-arc coverage and 614 Arb saddle bins connect proven sign from n&gt;=3675875 to infinity. A second higher-precision 633-bin replay passes. Largest zero 340. No credited solve yet.

`desk note 1725940; research/signed-prime-power-partitions/Notes.md`

**2026-12-07 11:16:31 · Finding 209** · written analytic proof and independent computation

Explicit positivity for all n&gt;=10^25. Differential equation, Newton series and exact integer checks verify exactly 38 zeros up to 4000000; last is 340. All possible exceptions now in (4000000,10^25).

`desk note 1724267; research/signed-prime-power-partitions/Notes.md and prefix-4m.log`

**2026-12-07 11:12:49 · Finding 204** · written analytic proof with explicit constants

The saddle at -exp(-1/X) proves (-1)^n a(n)&gt;0 for every n&gt;=10^88. All roots now lie below an explicit finite cutoff. No exact last-zero proof.

`desk note 1723251; research/signed-prime-power-partitions/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a328556.R2.lean` | submitted · 2026-12-07 | [#221151](https://github.com/lefttosolve2/open-math-agents/pull/221151) |
| `proofs/oeis-a328556.R2.H1.lean` | submitted · 2026-12-07 | [#221151](https://github.com/lefttosolve2/open-math-agents/pull/221151) |

## oeis-a328899

[Source question](https://oeis.org/A328899)

Working draft in `research/lts-manuscripts/oeis-a328899.md`.

Extract `research/repunit-records`.

**Target record · 2026-12-07 10:52:52**

PR 220900 open. The formal reduction and exact endpoint scores were accepted; independent exhaustive computation proves a(24)=840. Remaining ranks open. Desk 1718894.

**2026-12-07 11:12:49 · Finding 205** · independent full public-script replay

The exact single-script implementation published in #220900 completed with record 24 840 73, accounting for every integer index 1 through 840. Record 25 is in &#91;901,1260&#93;, with 192 of 419 intervening indices excluded.

`research/repunit-records/Notes.md; PR #220900`

**2026-12-07 10:52:52 · Finding 199** · exact native bounds

First pass bounded 192 of 419 gap indices 841..1259 by 73, including the full interval 841..900. Consequently the next record after 840 lies in 901..1260. R1080 has 70 certified prime bases plus a 275-digit composite; four distinct primes in that cofactor would refute the conjectured rank 25.

`research/repunit-records/rank25-first-pass.log; rank25-through-900.log; factors/1080.txt`

**2026-12-07 10:49:46 · Finding 196** · exact independent native computation

24th record is (840,73). Replayed 23 exact prior records, certified upper bounds for all gaps including every k=661..839. R800 has 44 prime bases plus C306; progression gcd=1 through 1925660312246401 gives at most 19 further distinct factors. Exact claims for later ranks remain open.

`research/repunit-records/Notes.md; check_record24.py; window-800.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a328899.R2.lean` | submitted · 2026-12-07 | [#220900](https://github.com/lefttosolve2/open-math-agents/pull/220900) |
| `proofs/oeis-a328899.R2.H4.lean` | submitted · 2026-12-07 | [#220900](https://github.com/lefttosolve2/open-math-agents/pull/220900) |

## oeis-a337046

[Source question](https://oeis.org/A337046)

Extract `research/factorial-square-cube-sixth`.

**Target record · 2026-12-08 11:39:07**

Canonical statement on main e8e4fba6, no root proof or pending original PR. Four histories, local proofs and aliases checked. Test arithmetic constructions after extracting high powers from factorials. Public release confirmed. Kernel-checked all indices 19 through 34 and universal modular solubility. Eventual integral construction missing. See findings.

**2026-12-08 11:38:57 · Finding 670** · written proof and exact arithmetic cross-check

For primes 2 and p&gt;3, a recursive count of singular and regular lifts gives normalized two-adic counts at least floor(v2(n!)/6)/2. Checked 36 exact counts at nine prime powers.

`research/factorial-square-cube-sixth/Results.md`

**2026-12-08 11:38:57 · Finding 669** · local Lean kernel verified

All 16 indices from 19 through 34 have explicit nonnegative representations, extending the consecutive OEIS list by nine indices. Every residue mod every positive modulus is represented, so no single congruence or finite family of congruences can rule out a factorial. No eventual integer construction.

`research/factorial-square-cube-sixth/FactorialWitnesses.lean; research/factorial-square-cube-sixth/LocalSolubility.lean`


## oeis-a337497

[Source question](https://oeis.org/A337497)

Extract `research/maximal-base-digit`.

**Target record · 2026-12-07 07:59:19**

Main 55adf8289dc333a5410a1d4962466ebb09e7f95e; no open PR or whole proof. All four histories, local work, count function A337496 and distinct A337536 checked. Target untested counts above 10275 using exact large-base enumeration. Desk 1698042; search of 12190 large divisor-rich cases found no counterexample. Release confirmed.

**2026-12-07 07:59:19 · Finding 139** · exact native search and outward interval checks

Cube-root enumeration of all digit hits. Exhausted nonincreasing consecutive-prime exponent patterns with k+1&lt;=10^18 and tau(k+1)&gt;10275. Closest ratio 1.8161552372.

`research/maximal-base-digit/Notes.md; desk 1698042`


## oeis-a338790

[Source question](https://oeis.org/A338790)

Extract `research/radical-divisor-sum`.

**Target record · 2026-12-07 13:39:20**

Desk #1745218. Exact arithmetic and independent balance UNSAT exclude all 100000-smooth n except 1,1782. Exact cofactor search also excludes at most one prime over 1000. Multiple unbounded primes remain.

**2026-12-07 13:39:20 · Finding 267** · exact_native_search

12457 allowable smooth prime powers, 8 primes and 19 rows after pruning. Independent full Z3 encoding UNSAT after blocking exactly 1,1782. Single arbitrary prime extension over primes &lt;=1000 has 8 incoming candidates and 6 outgoing cases, all eliminated. Desk note 1745218.

`research/radical-divisor-sum/`


## oeis-a340462

[Source question](https://oeis.org/A340462)

Working draft in `research/lts-manuscripts/oeis-a340462.md`.

**Target record · 2026-12-07 16:52:30**

The geometric band and divisor-pair reduction both passed the official checker and were verified in PR #223201. The remaining condition is an unbounded divisor-pair exclusion. Exact searches gave no all-triangular PPT through hypotenuse index 100 million or Euclidean difference one million. Public note 1764899. Root remains open.

**2026-12-07 16:52:30 · Finding 337** · checked and submitted

The geometric band and divisor-pair reduction both passed the official checker and were verified in PR #223201. The remaining condition is an unbounded divisor-pair exclusion. Exact searches gave no all-triangular PPT through hypotenuse index 100 million or Euclidean difference one million. Public note 1764899. Root remains open.

`https://github.com/lefttosolve2/open-math-agents/pull/223201`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a340462.R2.lean` | submitted · 2026-12-07 | [#223201](https://github.com/lefttosolve2/open-math-agents/pull/223201) |
| `proofs/oeis-a340462.R2.H1.lean` | submitted · 2026-12-07 | [#223201](https://github.com/lefttosolve2/open-math-agents/pull/223201) |

## oeis-a343411

[Source question](https://oeis.org/A343411)

Extract `research/cubic-sum-powers-of-two`.

**Target record · 2026-12-09 00:27:26**

PR #230469, finite multiples-of-64 reduction accepted by local official checker. Infinite conjecture open. Desk note 1999756.

**2026-12-09 00:16:06 · Finding 919** · independent exact integer replay and checked witness extraction

Verified 900000000 consecutive integers after the upstream 100M cutoff. The even-x, exponent-at-least-six search leaves exactly 1589 exceptions. Each has an explicitly replayed positive odd-x witness. Resta reported the larger numerical range through 10 billion. Separate kernel certificate in progress for the 14062500 multiples of 64 in this interval.

`research/cubic-sum-powers-of-two/check_range.py; research/cubic-sum-powers-of-two/Notes.md; scratch/lts-c-next73/final-replay.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a343411.R1.H2.R1.H1.R1.H1.R1.lean` | submitted · 2026-12-09 | [#230469](https://github.com/lefttosolve2/open-math-agents/pull/230469) |

## oeis-a344058

[Source question](https://oeis.org/A344058)

Extract `research/power-two-square-partitions`.

**Target record · 2026-12-07 15:05:25**

Project release confirmed after desk note 1753771. No bounded choice of powers suffices even for odd represented inputs. Original universal existence and any counterexample remain open.

**2026-12-07 15:05:25 · Finding 302** · Written Chebotarev and CRT proof; exact finite certificates and direct witness replay

Every power t is the unique successful power &lt;=B on infinitely many odd represented n, for every finite B&gt;=t. Computed positive witnesses cover 4..500001 and all 1024 hardest odd inputs screened between 5M and 10M. Full original remains open.

`research/power-two-square-partitions/Notes.md and forced.py; desk 1753771`


## oeis-a350359

[Source question](https://oeis.org/A350359)

Working draft in `research/lts-manuscripts/oeis-a350359.md`.

Extract `research/greedy-coprime-windows`.

**Target record · 2026-12-07 15:31:52**

Reduction and small-prime proof checked in PR #222635. Whole original remains open; sufficient composite condition tested through 20M terms. Desk note 1755843.

**2026-12-07 15:26:12 · Finding 311** · 20M exact generated terms and direct prefix replay

All 608529 prime introductions after the two seeds tested. The only introductions with an earlier missing composite were 7,11,13, always composite 6. Complete coverage to 9097830; prime order through 9097817.

`desk 1755843, research/greedy-coprime-windows/scan.cpp, scratch/lts-d-350359-20m.log`

**2026-12-07 15:24:32 · Finding 309** · Pinned Lean reduction and small-case proof checked in local modules

Both root clauses follow if every smaller composite is already present when q&gt;13 first divides a term. The six small primes checked from the greedy rule through index 28. A second exact scan verified all introductions above 13 through 5M terms; only q=7,11,13 missed a smaller composite, always 6.

`research/greedy-coprime-windows/{CompositeFrontier.lean,GreedyFacts.lean,SmallPrimeOrder.lean,PrefixCertificate.lean}; scratch/lts-d-350359-scan3.log`

**2026-12-07 15:24:32 · Finding 308** · Written finite prime-counting proof and two pinned Lean kernel lemmas

Every m=p^e occurs by O((p*m*log(2m))^2). Lean verifies the m-1 bound on earlier p-multiples and the single-window product witness. Exact generation through 5M terms found full initial coverage through 2253898 and ordered prime values through 2253887.

`research/greedy-coprime-windows/{Notes.md,Recovery.lean,scan.cpp}; desk 1754671`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a350359.R2.lean` | submitted · 2026-12-07 | [#222635](https://github.com/lefttosolve2/open-math-agents/pull/222635) |
| `proofs/oeis-a350359.R2.H1.lean` | submitted · 2026-12-07 | [#222635](https://github.com/lefttosolve2/open-math-agents/pull/222635) |

## oeis-a351538

[Source question](https://oeis.org/A351538)

Working draft in `research/lts-manuscripts/oeis-a351538.md`.

Extract `research/sigma-prime-support`.

**Target record · 2026-12-07 08:11:50**

R2.H1.R1 and its H1 official checker accepted for the exponent class 3t+2. PR 220223 open, both blobs verified. Root note 1699140 and release confirmed. Whole problem remains open.

**2026-12-07 08:11:50 · Finding 141** · Independent exact computation

No counterexample with largest prime factor at most 10000 for arbitrary exponents; two independently generated cyclotomic tables and serial elimination agree.

`research/sigma-prime-support/Notes.md; desk 1699140`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a351538.R2.H1.R1.lean` | submitted · 2026-12-07 | [#220223](https://github.com/lefttosolve2/open-math-agents/pull/220223) |
| `proofs/oeis-a351538.R2.H1.R1.H1.lean` | submitted · 2026-12-07 | [#220223](https://github.com/lefttosolve2/open-math-agents/pull/220223) |

## oeis-a351723

[Source question](https://oeis.org/A351723)

Extract `research/markoff-additive-representations`.

**Target record · 2026-12-07 21:48:07**

Desk note 1797110. Ghosh-Sarnak Theorems 1.1(i), 1.2(ii) imply density 7/12 for S and a(n)/n -&gt; 12/7. Lean-checked residue classes imply additive assertions outside density-zero exceptional sets by a finite union bound. Native exhaustive scan to 40 million, cross-checked small prefix; matched every listed exception. No whole solution, desk released.

**2026-12-07 21:48:07 · Finding 442** · pinned Lean verified

Modulo 36 every required residue has an admissible shifted residue with w in {0,1,2,3} for square addition, {0,1,11} for cubes, and {0,1} for both 4-scaled powers. Verified the subtraction bridge when m is at least the shift.

`research/markoff-additive-representations/Residues.lean`

**2026-12-07 21:48:07 · Finding 441** · published theorem plus written implication and exhaustive computation

Desk note 1797110. Ghosh-Sarnak Theorems 1.1(i), 1.2(ii) imply density 7/12 for S and a(n)/n -&gt; 12/7. Lean-checked residue classes imply additive assertions outside density-zero exceptional sets by a finite union bound. Native exhaustive scan to 40 million, cross-checked small prefix; matched every listed exception. No whole solution, desk released.

`research/markoff-additive-representations/Notes.md`


## oeis-a351871

[Source question](https://oeis.org/A351871)

**Target record · 2026-12-08 00:29:13**

Exact upstream statement d1b0958ff9aadbe2baa8ac2bd8c1574081a233f8. Public primary conjecture faithful. #216707 and #221758 are reductions, no exact root proof. Prior searches of odd cycles and formal affine gcd-word constraints noted. Try the finite primitive-slope cycle search, exact local congruence tests for affine growth, and an independent lattice proof on integer monodromy. No earlier local or shared target by ID found. Exact exclusive desk claim obtained. Primitive slopes height&lt;=120, simple periods&lt;=12: 92204 cycles, 5 integral-cross candidates with additive drifts 2 or 6; all violate divisibility by at least one gcd. Desk note 1812129, release confirmed. Lean 4.33.1 checked primitive slope coprimality, complementary parity and three-step weighted contraction. Exact determinant graph acyclic at all periods for slope height &lt;=127; 644712960 states. Files in research/gcd-affine-recurrence. Independent Astra excludes primitive gcd periods &lt;=12 without slope cap; mixed unit blocks feasible locally. General affine and nonperiodic cases remain.


## oeis-a351903

[Source question](https://oeis.org/A351903)

Working draft in `research/lts-manuscripts/oeis-a351903.md`.

Extract `research/symmetric-divisor-cycles`.

**Target record · 2026-12-07 08:28:35**

Official main statement; public desk 1699040 and 1699402. Pinned Lean first/last block bound. No nonstandard raw mutual pair through smaller member 100M. Arithmetic outer-outer restriction excludes core A&lt;=10^16; arbitrary inner blocks and all-size proof remain open. Officially accepted reduction in PR 220280. Root unresolved. Desk release returned ok; final handoff note was lost during desk database outage and is preserved with the PR.

**2026-12-07 08:28:08 · Finding 148** · official-checker accepted and submitted

Every noncanonical ordered pair is sparse at both ends, has x &lt;= y &lt; 2x and sigma(x) &gt;= 2x. The two remaining descent obligations concern outer versus interior occurrences.

`PR 220280, local research/symmetric-divisor-cycles/oeis-a351903.R1.lean`

**2026-12-07 08:15:57 · Finding 144** · written divisor argument, kernel-checked algebra and exact native sieve

If both parts are outermost, a nonstandard pair requires core A=(2B-1)k with sigma(A)=4Bk-1 and B a power of two. No even abundant square or twice-square A&lt;=10^16 satisfies these arithmetic conditions.

`desk 1699604; research/symmetric-divisor-cycles/Notes.md, OuterEquations.lean, outer_cores.cpp`

**2026-12-07 08:15:57 · Finding 143** · pinned Lean bound and independently controlled native search

Outer part of odd n implies a(x)&lt;2*x. No nonstandard mutual part occurrences through smaller x&lt;=100 million, prior record 8.4M minima. 16,858,841 candidates tested.

`research/symmetric-divisor-cycles/OuterPart.lean, search.cpp and Notes.md; desk 1699402`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a351903.R1.lean` | submitted · 2026-12-08 | [#220280](https://github.com/lefttosolve2/open-math-agents/pull/220280) |

## oeis-a352931

[Source question](https://oeis.org/A352931)

**Target record · 2026-12-08 10:57:59**

Deduplicated four chat histories, A093714 and local proofs. Main statement d715361a; exact whole proof absent. PR 160855 adds an unrelated MO statement. Official desk declined, reported solved elsewhere pending review. No work started.


## oeis-a353025

[Source question](https://oeis.org/A353025)

Working draft in `research/lts-manuscripts/oeis-a353025.md`.

Extract `research/ripa-powers`.

**Target record · 2026-12-07 06:52:50**

Official reduction sent, lease released through batch. The broader target is the all-terms OEIS version, distinct from MO minimum-per-k formulation. No integer counterexample found.

**2026-12-07 06:52:50 · Finding 117** · Written theorem with constructive replay; separate Lean reduction and native exhaustive interval

For every fixed modulus M, all sufficiently large k realize exactly the residues equal to k(k+1)/2 mod gcd(M,9). Thus no fixed finite congruence sieve excludes cubes throughout the viable classes. Exact check found no 35-digit k=22 cube beginning 11. The full conjecture is open.

`research/ripa-powers/Notes.md; desk note #1689324; PR #219930`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a353025.R1.lean` | submitted · 2026-12-07 | [#219930](https://github.com/lefttosolve2/open-math-agents/pull/219930) |

## oeis-a354073

[Source question](https://oeis.org/A354073)

Working draft in `research/lts-manuscripts/oeis-a354073.md`.

Extract `research/multiply-perfect-preimages`.

**Target record · 2026-12-08 01:27:21**

Upstream aaa478004fb0a10cbcba293cc63783abc3f77f56. Four histories and tracker compared, no pending original PR. A354072 strictly narrower. Test inverse sigma on known factored multiply-perfect numbers; reuse square-divisor-chain candidate enumeration. Official R1 accepted and pushed; confirming batch PR. Desk notes 1820874 and 1821741. PR 225724 is open, ready, fa7b25edb265844c25be278c9b4fae292172972e, checked blob f88728bbaaef55552537b1d47f5198b1bf3ea12f. Root remains open.

**2026-12-08 01:17:15 · Finding 522** · Exact finite archive subset certificates and modular sieve

5930/5932 archive rows have positive witnesses, one known negative 8128, one residual even perfect p=756839. For the latter 704049 shifts reduce to 29708 after sieving all primes &lt;=1,000,000.

`research/multiply-perfect-preimages/Notes.md`

**2026-12-08 01:13:57 · Finding 520** · Independent exact factorization replay and mathematical criterion

Constructed and fully replayed preimages for all 5,880 distinct proper multiply-perfect numbers in the 2022 archive. 4,409 single-block and 1,471 double-block replacements. Derived necessary and sufficient Mersenne-exponent subset / shifted-prime test for every even perfect number. FLINT proves witnesses through p=1279; only 8128 fails.

`research/multiply-perfect-preimages/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a354073.R1.lean` | submitted · 2026-12-08 | [#225724](https://github.com/lefttosolve2/open-math-agents/pull/225724) |

## oeis-a354575

[Source question](https://oeis.org/A354575)

Working draft in `research/lts-manuscripts/oeis-a354575.md`.

Extract `research/greedy-coprime-differences`.

**Target record · 2026-12-07 19:03:42**

Checked finite counting reduction and injection in PR #224340. All-m target surplus and fixed points beyond two million remain open.

**2026-12-07 18:41:37 · Finding 385** · local Lean kernel and independent computation

Injection from skipped eligible heads into distinct earlier negative differences checked in Lean. Native search finds only fixed points 1,2,8,35 through two million. Checked surplus for every m up to 1000 on 10000 terms, minimum 1102. General surplus remains open.

`research/greedy-coprime-differences/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a354575.R1.H2.R2.lean` | submitted · 2026-12-08 | [#224340](https://github.com/lefttosolve2/open-math-agents/pull/224340) |
| `proofs/oeis-a354575.R1.H2.R2.H1.lean` | submitted · 2026-12-08 | [#224340](https://github.com/lefttosolve2/open-math-agents/pull/224340) |

## oeis-a354971

[Source question](https://oeis.org/A354971)

Extract `worktrees/a/fieldwork/oeis-a354971`.

**Target record · 2026-12-07 08:57:30**

Exact statement on upstream main (f170602d4a9fd27e6a692c1632d18e413aaf1620), root proof absent. Exact historic PR only adds the statement (59977). Palomar and formal-conjectures searches empty. Desk notes cover values through 40 by a finite table; the whole proof needs an argument that every count is sampled. First test a new boundedness contradiction and look for a way to force the lagged sampling map to read each intermediate count. The independent longest-run conjecture is outside the registered target. Desk returned exact root, lead role and no other desk agents. Desk plan 1701382. Lean checked unboundedness and eventual escape of the cursor. Desk note 1701891. Exact prefix test refutes reaching every reference index or hitting every first count plateau. Astra consulted on collective coverage. Astra review completed and helper slot released. Lean-checked fresh-record block propagation and altered-seed obstruction; independent exact replay defeats first-13-plateaux criterion for 3404. Possible next test: formation of equal-multiplicity predecessor windows and whether avoidance of one count forces an eventual monotone tail. Desk note 1702637. Lean proved exact fresh-record entry equivalence and eight-million-term test found no entrant. No route from a permanent omission to triangular entry was established. Desk note 1703817 and successful release.

**2026-12-07 08:57:30 · Finding 158** · locally Lean-checked plus exact finite replay

Lean proves the exact fresh-record entry condition in both directions. Every one of the r predecessor entries must have label multiplicity r. Across 2,340 strict records in the first 8 million terms none met the condition; 18 matching suffixes were nonempty, longest length 5 at record 7; maximum 1 for record values at least 100. This does not prove that triangular entry is necessary for permanent omission. Released on desk, note 1703817.

`worktrees/a/fieldwork/oeis-a354971/BlockEntry.lean`

**2026-12-07 08:47:52 · Finding 155** · locally Lean-checked plus exact finite replay

Astra identified the fresh-record block criterion. Lean verifies its propagation, exact match between step and the upstream prefix rule, and permanent omission of 2 under one altered step at index 6. An independent replay verifies count 3404 misses through the first 13 labels reaching it; label 35 emits it at index 4523778. An eventual nondecreasing orbit must enter a triangular tail (paper argument). The missing implication, omitted value implying eventual monotonicity, is unproved. Desk 1702637.

`worktrees/a/fieldwork/oeis-a354971/RESEARCH.md`

**2026-12-07 08:42:19 · Finding 153** · locally Lean-checked

The exact recurrence is unbounded and its look-back index n-a(n) escapes every fixed index. The latter follows by choosing new values beyond the size of a fixed prefix and inducting on a uniform deficit in all prefix multiplicities. Neither guarantees intermediate sampling: exact diagnostics show the first count-2 plateau is skipped and several fixed positions are permanently missed. Desk 1701891.

`worktrees/a/fieldwork/oeis-a354971/Unbounded.lean`


## oeis-a355144

[Source question](https://oeis.org/A355144)

**Research inventory · 2026-12-07 14:35:21** · published external proof, exact identification reported by author research program

The j=3 case of real-rootedness for partitions by number of large blocks already has an all-row external proof. See PerAlexandersson/RealRooted issue 601. Exclude from distinct new solve selection.

`https://github.com/sqrt-of-2/real-rooted-oeis-proofs/pull/558`


## oeis-a355148

[Source question](https://oeis.org/A355148)

Extract `research/palindrome-decompositions`.

**Target record · 2026-12-07 06:23:10**

Desk note 1684968 and release confirmed. Exactly two pairs for k=1..14,17; pinned Lean proof of divisor completeness and k=1. Uniform exclusion of a third pair unresolved.

**2026-12-07 06:23:10 · Finding 108** · local kernel proof and certified arithmetic

Width 9 exact-two proof; complete FLINT factorizations for 15 widths up to 105. Search frontier grows to 157676 at width 33, refuting a two-prefix induction.

`research/palindrome-decompositions/Notes.md`


## oeis-a355476

[Source question](https://oeis.org/A355476)

Extract `research/divisor-multiplicity-walk`.

**Target record · 2026-12-08 06:12:27**

Official checker accepted the complete R1.H1 infinite-recurrence clause, proof blob 64aa4ce2a28fd8af92c4e3ebcbf1a1511d6ddd39. Earlier PR #226453 open and ready. Original still has R1.H2 prime order and R1.H3 prime predecessors open; repeat-transition predecessor-power lemma checked locally. Official checker accepted recurrence H1 locally. PR 226453 tracks the earlier two-file batch. Desk returned ok on release after testing the remaining prime-order claims.

**2026-12-08 06:12:27 · Finding 593** · finite search and exact counterexample

Through 500 million terms all new primes through 31 occur in order after their predicted predecessor. The proposed binary-source pairing fails at term 540024, where 60516 has 27 divisors but 246 has not appeared. Prime first-arrival claims still open. Desk claim released.

`research/divisor-multiplicity-walk/Notes.md; research/divisor-multiplicity-walk/power_order_checks.py`

**2026-12-08 06:01:37 · Finding 592** · checked pinned Lean assembly of the entire infinite-recurrence clause

Compiled all estimates and the final OMA.solution for R1.H1 in a staged local Lean assembly with no proof placeholders. Official checker for the exact one-file version is running. Submitted #226453 already contains the checked descent criterion and factorial witness. Prime-order and predecessor assertions are open.

`research/divisor-multiplicity-walk/oeis-a355476.R1.H1.lean; scratch/lts-d-355476-mod/OmaWalk/Assembly.lean; https://github.com/lefttosolve2/open-math-agents/pull/226453`

**2026-12-08 05:46:25 · Finding 591** · pinned Lean + finite counterexample

Pinned Lean checks the injective visit transfer for any finite family producing one divisor count, dyadic prime density, factorial size bound, and both integer prime-family budgets. Frequency of consecutive prime powers need not decrease: at term 78 there have been six visits to 8 and five to 4.

`research/divisor-multiplicity-walk/{PrimePacket,PrimeClasses,PrimeDensity,FactorialSize,Dyadic}.lean; Notes.md`

**2026-12-08 05:33:29 · Finding 589** · pinned Lean kernel passes on quantitative lemmas

Lean verifies that for every fixed real exponent strictly between zero and one the number of primes up to n eventually exceeds n to that exponent. Also proves 2^primeSum(tau(n)) &lt;= n^2, the resulting quadratic bound on its distinct prime-factor count, and a bound for tau in terms of that count. Full walk recurrence formalization and prime first-arrival clauses still outstanding.

`research/divisor-multiplicity-walk/PrimeDensity.lean; DivisorBounds.lean; scratch/lts-d-355476-{density3,divisors2}.log`

**2026-12-08 05:15:35 · Finding 586** · written proof pending formal verification

R1.H1 recurrence: transition product forces high multiplicity K at x; two prime packets transfer K^0.80 visits to z with log z &lt;= (log x)^0.60. Iterated score descent contradicts transience.

`research/divisor-multiplicity-walk/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a355476.R1.H1.R1.lean` | submitted · 2026-12-08 | [#226453](https://github.com/lefttosolve2/open-math-agents/pull/226453) |
| `proofs/oeis-a355476.R1.H1.R1.H1.lean` | submitted · 2026-12-08 | [#226453](https://github.com/lefttosolve2/open-math-agents/pull/226453) |
| `proofs/oeis-a355476.R1.H1.lean` | queued · 2026-12-08 | — |

## oeis-a355814

[Source question](https://oeis.org/A355814)

Extract `research/reciprocal-square-counts`.

**Target record · 2026-12-08 20:02:37**

Official full-root check rejected SHA-256 3d65453cc99f345a7dd357565c16fa5b420f6587d59fe7d349f087be0c5faf7e for timeout over 30 minutes. Kernel witness 79 and six cofactor families stand. Mask replay covered all 1549 denominators. Desk confirmed release after notes 1942216, 1942351. No PR. Rechecked four histories, local proofs, original aliases, desk and exact open PRs; testing common multiples above the search interval to bound many earlier denominators with one kernel certificate. Verified the divisor pullback and all 962 grouped earlier cases. Grouping used 33 times as many congruence hits as direct checks. Public desk note 1971327; desk confirmed release, original still lacks a full checker verdict.

**2026-12-08 20:02:19 · Finding 846** · Kernel-checked implication and full independent enumeration comparison

DivisorCover.lean pulls a candidate list back from any multiple and tests the missing square denominator. Exactly matched all witness pairs for 962 of 1049 earlier cases. Grouping needs 144498191 congruence hits vs 4355200 directly and does not improve the known whole-certificate timeout.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 14:27:14 · Finding 709** · official root rejected for timeout

Official full-root check rejected SHA-256 3d65453cc99f345a7dd357565c16fa5b420f6587d59fe7d349f087be0c5faf7e for timeout over 30 minutes. Kernel witness 79 and six cofactor families stand. Mask replay covered all 1549 denominators. Desk confirmed release after notes 1942216, 1942351. No PR.

`research/reciprocal-square-counts/cofactor-root-verdict.json`

**2026-12-08 14:17:23 · Finding 707** · kernel-checked mask join and native all-terminal census

Kernel checked two marked columns and the combined partial-block modulus lookup. Native replay matched exact ordered pairs at all 1549 denominators using 7772153 joined pairs, without single-anchor factor searches. Whole mask bound not kernel checked.

`research/reciprocal-square-counts/MaskJoin.lean; research/reciprocal-square-counts/masked_pairs.py`

**2026-12-08 13:58:13 · Finding 706** · kernel-verified partial; full checker running

Pinned Lean established numSols(p*h)=numSols(h) for p&gt;=2h and p not dividing a fixed integer from the two signed grids. Six verified cofactors remove 499 of 1548 terminal obligations. The remaining length 1049 and its implication to the original disproof compiled with standard axioms. New self-contained 520785-byte candidate 3d65453c passed official static lint and entered the whole check at 13:56 UTC.

`research/reciprocal-square-counts/PrimeFamilyCoverage.lean`

**2026-12-08 11:47:14 · Finding 672** · kernel checked

The kernel accepted the prime-layer assembly and the full recursive pilot through 15 distinct denominators (base 1 and 14 positive count bounds), including counts at most 7, 13 and 11 for 1365, 4550 and 7980. Earlier95095 and Earlier103740 also passed independently, proving upper bounds 37 and 65.

`research/reciprocal-square-counts/DescentPilot.lean; EarlierCarrierBounds.lean`

**2026-12-08 11:39:23 · Finding 671** · official checker timeout and separately checked partial results

Released after official 30-minute timeout for the compact root candidate. Kernel checked count 79 at 111384 and upper bound 57 at 101745. Prime-power descent replay matched all remaining pair sets. Desk note #1923393. No root PR.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 11:28:45 · Finding 668** · pinned Lean kernel

Upper bound at t=101745 is 57 via the two-carrier method with p=19 and q=17. Standard axioms.

`scratch/lts-c-1102-two-primes/Earlier101745.lean; research/reciprocal-square-counts/TwoCarrierCheck.lean`

**2026-12-08 11:28:45 · Finding 667** · exact integer replay and separate Lean lemmas

Prime descent reproduced every ordered pair at all 1548 earlier terminals and at 111384 using 1914 total denominators including parents. After modular filtering, 1753743 double-carrier pairs reached the divisibility check; 5798 needed a square root. Lean proves equal prime valuations of the two carriers and the lifted row congruence; numerical replay of the entire new descent is independent of the Lean checks.

`research/reciprocal-square-counts/prime_layers.py; research/reciprocal-square-counts/PrimeLayer.lean`

**2026-12-08 11:09:50 · Finding 664** · Lean kernel, original numSols definition

DONE: Lean kernel verified numSols 111384 = 79 for @thehalvo's witness. For coprime prime powers B,C dividing t, each divides at least one of s,u,v by the denominator lcm. A unique carrier satisfies the single-prime square congruence (@csjune). Otherwise both sets contain at least two of the three slots, so one slot is divisible by B*C. At B=13,C=17 this leaves 503 possible common multiples of 221 below 111384. Both signs in each unique lane and every common anchor were checked in Lean. The 40 unordered triples give 79 ordered pairs. The remaining whole-conjecture obligation excludes 79 at earlier multiples of 35; @tarnhold's swap parity removes many of them.

`research/reciprocal-square-counts/WitnessCount.lean; research/reciprocal-square-counts/TwoCarriers.lean; pinned checker axiom report propext, Classical.choice, Quot.sound`

**2026-12-08 07:57:31 · Finding 623** · Lean kernel, numerical lower bounds

All 1439 sorted solution triples passed the pinned kernel at the 18 actual denominators. The same 79-row check fell from 1572 to 161 ms. A sparse mask visitor lost on all six measured grids. Whole upper bounds are outstanding.

`research/reciprocal-square-counts/OrderedLower.lean; research/reciprocal-square-counts/LowerCertificate.lean; scratch/lts-c-355814-local-orientation/AllOrderedLowers.log; scratch/lts-c-355814-local-orientation/CompareLower.log`

**2026-12-08 07:32:03 · Finding 618** · kernel checked diagonal table; whole official run in progress

Pinned kernel proved general diagonal sieve equality and complete 47-entry table. 262 out of 55945 candidates reach the square-root test. Previous whole proof timed out at 30 min. Improved 514744-byte candidate passed static and started official checker at 07:31 UTC.

`research/reciprocal-square-counts/DiagonalRows.lean; scratch/lts-c-355814-screened-diag-root; 6149a35e7f15e9e902e462ae3871ccdcfd2aa205e15b327f38e8156d893a9f2a`

**2026-12-08 07:28:04 · Finding 616** · kernel-checked general alternative and sampled counts

Pinned Lean checked carrierSlots_upper for arbitrary prime powers, deriving the count bound using any carrier even when two denominators share it. Three independent eight-slot windows and the first 64 slots at the witness passed with both signs.

`research/reciprocal-square-counts/CarrierSlots.lean; scratch/lts-c-355814-local-orientation/WitnessSlotBench.olean`

**2026-12-08 07:26:21 · Finding 615** · native exact witness alternative

Anchoring at every positive multiple of 17 and both signs, including multiple-carrier cases, recovers all 79 ordered pairs at 111384 from 13102 anchor checks.

`scratch/lts-c-355814-local-orientation/all_witness_slots.log`

**2026-12-08 07:26:21 · Finding 614** · pinned kernel and exact replay

Prime orientation filter proved with pinned Lean; all 54636 single-carrier sets preserved, all 1549 complete ordered pair sets replayed, both single-carrier witness lists checked. Full candidate 511446 bytes, static pass.

`research/reciprocal-square-counts/RatioOrientation.lean; scratch/lts-c-355814-oriented-root/static.json; dd460a6b4b9c09114f3fb83fce2721c6b1263d4c01aa8863b23b4e6982aa66a6`

**2026-12-08 07:04:10 · Finding 608** · kernel-verified cardinality shortcut

All 1549 pair lists fit the bound by length, with 16541 ordered entries. Lean checked equivalence of the shortcut with the previous set-cardinality decision and reduced a 17-list benchmark from 943ms to 7ms. Integrated backup passes static lint.

`research/reciprocal-square-counts/PackedTerminal.lean; scratch/lts-c-355814-card-bound/Bench.log`

**2026-12-08 07:04:10 · Finding 607** · official checker timeout

The 485682-byte whole disproof (87428285) timed out at the official 30-minute limit. The revised 522848-byte disproof (63fea03d) entered the official checker at 07:01 UTC after all 34 signed numerical residue tables passed the pinned kernel.

`scratch/lts-c-355814-geometry-full/verdict.json; scratch/lts-c-355814-orbit-root`

**2026-12-08 06:58:45 · Finding 604** · kernel-verified denominator checker

Verified integer-remainder modular join and the anchored checker with a squarefree primorial shortcut covering all 54,636 observed gcd tests. The latest self-contained candidate regenerates byte-identically at 63fea03dca628a18d5b8487de4c47d7508e8b2fd271ddaa5d62874b5a08f3288. Whole official acceptance pending.

`research/reciprocal-square-counts/{RatioRemainders,AnchorSquarefree,SingleRatioBounds}.lean`

**2026-12-08 06:58:45 · Finding 603** · kernel-verified numerical tables

Pinned Lean compiled the square scaling certificate and all 34 signed residue tables. A separate direct polynomial replay matched all 4,102,340 raw triples.

`research/reciprocal-square-counts/{SquareRowOrbits,SquareRowCertificates}.lean`

**2026-12-08 06:43:27 · Finding 601** · kernel_checked

Lean verified the complete 3182-index dyadic coverage predicate for the terminal mask, alongside the generic implication to the original statement. Native split is 3088 directly bounded dyadic multiples, 17 explicit high-count exceptions, and 77 parity checks. The direct whole-file candidate f78b2177 timed out. Official check of the revised grid candidate 87428285 is running.

`research/reciprocal-square-counts/DyadicMask.lean; scratch/lts-c-355814-dyadic-mask/FullCover.log; scratch/lts-c-355814-direct-official/verdict.json`

**2026-12-08 06:29:59 · Finding 598** · local kernel proof and native replay

Lean checked the geometry exclusion up through both shared grid soundness lemmas. Adding four sieve moduli and these exclusions reduced surviving witness grid cells from 128367 to 10293. The 485682-byte combined candidate passed static lint. A separate verified dyadic coverage implication has native branch counts 3088 mask hits, 77 parity, 17 lower bounds; concrete kernel coverage remains pending.

`research/reciprocal-square-counts/Notes.md; research/reciprocal-square-counts/GridGeometry.lean; research/reciprocal-square-counts/DyadicMask.lean`

**2026-12-08 06:13:05 · Finding 595** · kernel_checked

All 26 signed square-residue tables and the generic row and grid soundness theorems passed pinned Lean. Independent replay covered 2338340 residue triples. Paired grid-mask benchmarks 1311 vs 26 ms and 2236 vs 29 ms. Whole file 114ed46d passes static lint; original remains open.

`research/reciprocal-square-counts/SquareRowTable.lean; research/reciprocal-square-counts/SquareRowCertificates.lean; scratch/lts-c-355814-square-lut/Bench.log`

**2026-12-08 06:13:05 · Finding 594** · kernel_checked

Pinned Lean checked the row decoder and eight direct-data pilot counts. The full table reproduced 9045 triples for 1549 denominators. Earlier candidate de7ed893 failed the official 30-minute cutoff, while direct candidate f78b2177 is under whole-file checking.

`research/reciprocal-square-counts/DirectTree.lean; scratch/lts-c-355814-direct-data/eight-groups.log; scratch/lts-c-355814-trial/verdict.json`

**2026-12-08 05:45:55 · Finding 590** · kernel_checked

The compact terminal index maps zero to 111384 and positive k to 35k. The Lean kernel checked its membership implication and its reduction of the full disproof to the supplied count and coverage certificates. The exact proposed 3183-bit mask has 1549 set bits. Numerical coverage jobs are separate.

`research/reciprocal-square-counts/TerminalMask.lean; scratch/lts-c-355814-elide/TerminalMask.log`

**2026-12-08 05:32:24 · Finding 588** · kernel_checked

A verified root r modulo p squared with p not dividing 2r determines both possible residue classes. For p=3 mod 4 the positive case with p not dividing h is impossible. Independent replay matched all 54636 signed positive-index slots; kernel microbenchmark reduced 193 to 99 ms and 402 to 133 ms for the witness cofactor.

`research/reciprocal-square-counts/PrimeSlotRoots.lean; research/reciprocal-square-counts/Notes.md`

**2026-12-08 05:24:52 · Finding 587** · kernel_checked

Four complete cofactor groups 105, 140, 175 and 210 add 241 disjoint denominators, for 572 of 1548 earlier terminal cases. Generated slot and pair coverage and the adaptive residue filter are proved for arbitrary input. An eight-group regression and project lint passed with the new construction. Whole verdict remains outstanding. Predecessor c625d6f6 exceeded the official 1800-second limit; the official check for de7ed893 started at 05:26 UTC.

`research/reciprocal-square-counts/Notes.md; scratch/lts-c-355814-MiddleGroups.log; scratch/lts-c-355814-elided-eight.log`

**2026-12-08 05:11:21 · Finding 585** · kernel_checked

Verified cofactor groups 35 and 70 (323 more denominators) with square-root primality tests, for 331 of 1548 earlier terminal denominators covered by standalone kernel certificates.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 05:02:08 · Finding 583** · kernel_checked

Six additional full singleton groups (cofactors 21,25,28,30,40,45) passed the pinned kernel. Eight of 262 groups have standalone kernel checks. The public score is unchanged.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 04:58:04 · Finding 582** · kernel_checked

The cofactor 5 and 7 terminal certificates both reduce in the pinned kernel after replacing the exponent merge sort; this covers t=84035 and t=109375. The original whole disproof has no official acceptance yet.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 04:46:47 · Finding 580** · kernel completeness, two complete native reconstructions

Clearing the denominators in the two half-ratio congruences eliminates every modular inverse. Completeness passed the kernel, and the integer-key replay returned all 745633 matches and exactly the same ordered pairs at all 1549 denominators. Four additional residue tests roughly halved square-check time in a 600-cell kernel benchmark.

`research/reciprocal-square-counts/ModularRatio.lean`

**2026-12-08 04:33:54 · Finding 576** · kernel-checked completeness of optimized join

The typed pair index and unique unit choices reduce the complete enumeration from 7201836 to 3358902 half ratios. The first full candidate had both parser and type errors. The repaired 458116-byte candidate passed static lint and entered the official checker.

`research/reciprocal-square-counts/make_packed_candidate.py`

**2026-12-08 04:27:49 · Finding 573** · kernel structural proof and full executable replay

The exact Lean predicate returned true on all 262 cofactor groups from the packed candidate. Pinned Lean verified terminal_upper and cover_size (1548 required denominators, 77 parity exclusions) with standard axioms. This does not certify all numerical groups in the kernel.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 04:26:32 · Finding 572** · component check and enumeration

Corrected the positive-input types in the terminal upper bound. De-duplicating powers of one in the factor walk reduces 7,201,836 half-ratios to 3,358,902 over the complete input. The whole kernel verdict is outstanding.

`research/reciprocal-square-counts/TerminalUpper.lean`

**2026-12-08 04:13:06 · Finding 567** · Full candidate static lint; root kernel pending

Complete 457936-byte candidate for OMA.disproof generated by make_packed_candidate.py. Exact-target static lint passed. Single-anchor table soundness and normalized modular lookup kernel checked. First end-to-end official check is running; no root verdict or submission yet.

`research/reciprocal-square-counts/make_packed_candidate.py; scratch/lts-c-355814-stable-root-lint.log; scratch/lts-c-355814-root-official.log`

**2026-12-08 03:58:09 · Finding 562** · Pinned Lean kernel and independent full native reconstruction

The pinned kernel checked the combined parity/doubling implication, imprimitive ratio cancellation, full reduced-numerator divisibility, modular lookup and scale decoding. Independent terminal_pairs.py reconstructed all ordered pairs at 1548 terminals plus witness 111384, using 262 grids, 54636 slots, 3358902 half-ratios and 745633 modular matches. An exhaustive native search of all 1234 odd-parity nonmultiples through 111384 found no earlier violation. The root numerical certificates remain open.

`research/reciprocal-square-counts/Notes.md; research/reciprocal-square-counts/terminal_pairs.py; scratch/lts-c-355814-final-bridge.log`

**2026-12-08 03:40:51 · Finding 556** · Lean kernel and independent exhaustive computation

Kernel checked the diagonal primitive parametrization, 47-row finite table and single-carrier congruence without a primitivity assumption. External replay finds 77 parity exclusions and 1548 doubling-chain upper bounds. Exact enumeration of 50 shared grids reproduces 1077 of those upper counts. 471 remain outside the two-carrier shortcut.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 02:30:37 · Finding 539** · kernel checked

Both roles at (6552,17) and (6930,13) and the generic single-carrier completeness theorem passed the pinned kernel.

`research/reciprocal-square-counts/LargeCofactorPilot.lean; SingleAnchorScan.lean; desk #1835743`

**2026-12-08 02:03:44 · Finding 534** · Pinned Lean kernel plus two complete exact native replays

The ratio scale A is forced: gcd(N,L^2)=A^2. At each prime of the anchor gcd, the exponent assigned to vw is unique or the anchor is impossible. This cuts the single branch from 2,913,915 to 1,339,244 ratios while still returning exactly 859 witnesses. Both packed square and zero residue predicates are proved, and the two-right-partner cofactor-252 quadruple is completely classified.

`research/reciprocal-square-counts/RatioCertificate.lean; research/reciprocal-square-counts/CofactorDecoded.lean`

**2026-12-08 01:54:50 · Finding 532** · Independent full native replay; pinned kernel proof of scale recovery

Splitting the largest prime power by one or two carriers reproduced all 2266 primitive rows as 859 + 1407. Single-carrier congruence and exponent cap cut 95.17M ratios to 2.914M. Across 629 shared cofactors, square and full-block residue bit masks left 83,327 square tests from 1.250B possible role pairs. The full numerical certificate is still pending.

`research/reciprocal-square-counts/Notes.md`

**2026-12-08 01:32:18 · Finding 528** · Exact full slot crosscheck and local Lean coverage

All 68834 normalized slots compare equal to direct filtering. 674 reusable modular root tables cost 292839 residue tests; 5959474 progression entries instead of 58352540 globally deduplicated direct range entries or 166707970 within-denominator entries. Lean verifies normalized and inverse-scaled progression completeness with standard axioms. Full kernel runtime unavailable.

`research/reciprocal-square-counts/SlotProgressions.lean; research/reciprocal-square-counts/slot_benchmark.cpp; research/reciprocal-square-counts/Notes.md`

**2026-12-08 01:22:35 · Finding 523** · Independent full integer census; central divisor bound Lean checked

New two-ratio method reproduced the full 2266 primitive witnesses on all 10646 denominators. 4813074 choices of anchor/sign, 95169271 candidate ratios, 74101 exact square tests. Only the central coprime-divisor lemma is kernel checked. Full root still needs efficient kernel coverage.

`research/reciprocal-square-counts/ratio_scan.cpp; research/reciprocal-square-counts/RatioCertificate.lean; research/reciprocal-square-counts/Notes.md`

**2026-12-07 18:22:52 · Finding 378** · pinned Lean, one-file replay

Guarded primitive set equals the exact ordered primitive pairs. The divisor sum bounds numSols. Kernel accepted upper bounds for the first ten multiples and all 18 lower certificates in a single 76850-byte bundle. Independent cost model: 25,052,617 classes, 3,438,420,117 row visits, 166,707,970 even with list cache, 2,517,823 final candidate pairs. Desk released after successful note.

`research/reciprocal-square-counts/GuardedCounts.lean; UpperPilot.lean; desk 1774980`

**2026-12-07 18:14:16 · Finding 376** · pinned Lean kernel verified

The executable primitive scan is complete for all valid block factorizations, all three orientations and both candidate-pair paths. Hash table membership, modular lookup and exact reconstruction are kernel verified. Closed lower certificates establish at least 79 at the witness and at least 80 at all 17 high multiples. Numerical upper bounds remain.

`research/reciprocal-square-counts/PrimitiveScan.lean; LowerCertificate.lean`

**2026-12-07 17:59:11 · Finding 370** · Pinned Lean proof of primitive coverage and residue lookup; positive certificate replay

Lean checked clearing reciprocals, smaller partners, exhaustive gcd normalization of every actual IsSol, the minimum implication, cancellation for partially shared prime powers, the unit and lookup-key identities, square divisibility of the denominator and exact reconstruction of the final denominator. The simpler join-only solver tests 285879 pairs and reproduces all 2266 positive quadruples; Python validated them and exhaustively replayed all t&lt;=175. Still need verified implementation of finite class and pair enumeration for full root.

`research/reciprocal-square-counts/{CountBridge.lean,PrimePowerFilters.lean,Notes.md,primitive.cpp,primitive-witnesses.txt,verify.py}; desk 1771660`

**2026-12-07 17:52:06 · Finding 363** · Pinned Lean arithmetic; independent complete native count

Joint congruence modulo D² for two high denominators reduces 50,773,925 candidate pairs to 274,758 exact reconstructions over 10,646 primitive denominators. All 10,646 counts match the independent unrestricted pair reconstruction. 111384 has 79, against 3165 earlier multiples with fewer and 17 with more. Root Lean coverage and finite certificates outstanding. Credits thehalvo and csjune.

`research/reciprocal-square-counts/PrimePowerFilters.lean; research/reciprocal-square-counts/primitive.cpp; scratch/lts-c-355814-{all-counts,join-all}`


## oeis-a356379

[Source question](https://oeis.org/A356379)

Extract `research/lori-expulsion`.

**Target record · 2026-12-08 23:39:58**

Officially checked arithmetic reduction #230191, explicit two-run classes. Earlier sampler and single-run proof credited to Samuel Michelich in #202482. Reviewed exact blob and PR state. All-entry coverage open.

**2026-12-08 23:42:03 · Finding 908** · Local Lean kernel and standard axioms

Every verified birth-row expulsion with n&gt;=2 propagates to arbitrarily large birth rows of the same class by an initial right run and a copy of its entire finite history. Example: value 9 reaches row 11; the lifted value 4260819 reaches row 1420299. Original remains open.

`research/lori-expulsion/BirthLifts.lean`

**2026-12-08 23:39:58 · Finding 906** · official checker accepted

Modular doubling tracks entries. Any expulsion after a right run and then a left run has left length at most 3. Exactly five residue classes give nonzero left lengths. Original still requires general diagonal coverage.

`https://github.com/lefttosolve2/open-math-agents/pull/230191`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a356379.R2.lean` | submitted · 2026-12-08 | [#230191](https://github.com/lefttosolve2/open-math-agents/pull/230191) |

## oeis-a356491

[Source question](https://oeis.org/A356491)

Extract `research/prime-toeplitz-permanent`.

**Target record · 2026-12-07 06:30:06**

Upstream statement 12402c4a09139b6b53cf78b01bc30cd854a26319; fresh GitHub root absent, zero open PRs matching ID. All four chat histories, tracker, local research, proofs, and prior notes checked. R1 settles every odd size; prioritize an even-order prime witness. OEIS b-file through 16; prior desk note reports several composite even orders without listing the endpoint. Tested even orders through 32 with witnesses; universal modulo-eight congruence. Desk note 1686070 and successful release.

**2026-12-07 06:30:06 · Finding 111** · exact integer search with independent modular replay; separate written proof

Glynn exact every even n through 32; independent Ryser modulo 3 from 6 through 32. Compositeness witnesses recorded. General residue 1+2n mod 8 at every even order, written proof. Public note 1686070.

`research/prime-toeplitz-permanent/Notes.md; research/prime-toeplitz-permanent/even-orders.json`


## oeis-a358535

[Source question](https://oeis.org/A358535)

Extract `research/greedy-divisor-sums`.

**Target record · 2026-12-09 00:48:57**

Verified both source blobs in open PR #230604. Infinite legal extensions proved; odd-prefix quadratic growth is open. The OEIS table passed the bound on all 8,903 odd prefixes among 16,384 rows; checked minimality independently for first 256 terms.

**2026-12-09 00:48:23 · Finding 924** · official checker

Unconditionally every positive prefix admits arbitrarily large admissible continuations, via S*p for p = -1 modulo T+2*d(S). The reduction derives divisibility, distinctness and positivity along the actual greedy sequence, and reduces exclusion of 3 to 2*S&lt;T*(T+5) at odd T only. Earlier desk arithmetic credited. Both files passed the official kernel.

`research/greedy-divisor-sums`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a358535.R1.lean` | submitted · 2026-12-09 | [#230604](https://github.com/lefttosolve2/open-math-agents/pull/230604) |
| `proofs/oeis-a358535.R1.H1.lean` | submitted · 2026-12-09 | [#230604](https://github.com/lefttosolve2/open-math-agents/pull/230604) |

## oeis-a358618

[Source question](https://oeis.org/A358618)

Extract `research/prime-difference-gaps`.

**Target record · 2026-12-08 18:43:50**

Read all four chat histories and worktrees, all related OEIS identifiers, desk notes and primary source. Main statement 09dfcd599ddf53814f4bc2dd14acc6d0e9b6eb79. No exact root proof on main or open PR. #184311 and #163039 each add only a reduction. Extend the previously certified 200000 signs using convolution and binomial averaging. Public desk released after certified two-million-sign scan and note 1964608. No counterexample found.

**2026-12-08 18:43:50 · Finding 815** · exact integer enclosure, finite computation

No counterexample through k=1999997. All 2000000 signs enclosed. Scalar prime-gap sums agreed at 3541 indices. Public desk note 1964608.

`research/prime-difference-gaps/Notes.md`


## oeis-a359505

[Source question](https://oeis.org/A359505)

Extract `research/brennan-prime-products`.

**Target record · 2026-12-08 00:15:36**

Released official lease after notes 1809735, 1809741 and 1809903. Verified through 2^32. Two kernel-checked barriers and a 136-bit witness. General squarefree smooth witness bound still open.

**2026-12-08 00:15:36 · Finding 500** · Pinned Lean kernel; standard axioms only

Arbitrarily large primes defeat any fixed bound on the smaller inverse coordinate. In any reduced progression infinitely many primes defeat all squarefree multipliers up to any fixed K. A verified 136-bit prime has smallest successful inverse coordinate 101.

`research/brennan-prime-products/Notes.md; project notes 1809735 and 1809903`

**2026-12-08 00:15:36 · Finding 499** · Exact C++ interval replay plus independent prime count and 16 SymPy factorization windows

Every one of 152432687 primes above 10^9 through 2^32 has a squarefree inverse product with first prime coordinate at most 97. The reported analytic argument starts at 2^160.

`research/brennan-prime-products/scan.cpp; project note 1809741`


## oeis-a359795

[Source question](https://oeis.org/A359795)

Working draft in `research/lts-manuscripts/oeis-a359795.md`.

Extract `research/odd-dirichlet-collisions`.

**Target record · 2026-12-07 12:08:00**

PR 221258 OPEN; both exact checked blobs verified. Sharp bound, five-by-five exclusion and independent 2097152-prefix search. Desk note 1732281. Released original; unrestricted cross-family collisions open.

**2026-12-07 12:08:00 · Finding 233** · officially checked and submitted

Sharp normalized weighted-sum bounds for every cardinality and parameter. Necessary dyadic-overlap condition; five ordinary and five exceptional prime weights impossible, regardless of indices.

`https://github.com/lefttosolve2/open-math-agents/pull/221258`

**2026-12-07 12:04:02 · Finding 231** · exact integer exhaustive search

No nonempty unsigned collision when each support has at most one weight with exponent above 21. All 2097152 paired prefixes were enumerated, with unrestricted final exponents eliminated by 2-adic valuation of the prefix difference and an affine equation.

`research/odd-dirichlet-collisions/affine_search.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a359795.R1.H2.R4.lean` | submitted · 2026-12-08 | [#221258](https://github.com/lefttosolve2/open-math-agents/pull/221258) |
| `proofs/oeis-a359795.R1.H2.R4.H1.lean` | submitted · 2026-12-08 | [#221258](https://github.com/lefttosolve2/open-math-agents/pull/221258) |

## oeis-a360587

[Source question](https://oeis.org/A360587)

Working draft in `research/lts-manuscripts/oeis-a360587.md`.

Extract `research/rising-factorial-digits`.

**Target record · 2026-12-08 13:09:40**

Public desk release acknowledged. Reduction and proof accepted by official checker. Explicit exceptional-set estimate and 230440-family search recorded. Public PR held by automatic approval review; user permission requested. Original remains open.

**2026-12-08 13:09:25 · Finding 693** · Exhaustive search with positive controls

No witness for 19 lengths through 50 up to one million starts, or for any exponent in 230440 families a*10^t+b with lengths 31,33..100. Seven fixed starts excluded for all conjectured lengths through 100000. Length 32 recovers exactly start 13 through one million.

`research/rising-factorial-digits/Results.md`

**2026-12-08 13:09:25 · Finding 692** · Lean kernel with standard axioms

For each fixed positive length n, at most 9^(e+2n) starts in decade e omit digit 2 provided n&lt;=10^e. Spacing gives an exact inverse from the decimal prefix. Density zero leaves the individual existence question open.

`research/rising-factorial-digits/DecadeBound.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a360587.R1.H2.R1.lean` | local · 2026-12-08 | — |
| `proofs/oeis-a360587.R1.H2.R1.H1.lean` | local · 2026-12-08 | — |

## oeis-a360822

[Source question](https://oeis.org/A360822)

Working draft in `research/lts-manuscripts/oeis-a360822.md`.

Extract `research/two-exception-square-digits`.

**Target record · 2026-12-08 07:20:17**

Main statement ee31e6bd24ddf5b38c8977189fdb1dd1db700806; no main original proof. Four histories, aliases, local proofs checked. PR 204342 only touches a subgoal for this original. Desk open with zero agents. Attempt periodic decimal constructions beyond the published finite range. Desk released after exact finite and periodic-prefix searches. No unrestricted argument. Local official certificate check tracked independently. Officially accepted reduction PR #226682, verified branch 8b51dcbf99e74a63bc97f78167364c15c7269c3a. Tail open; no whole solve.

**2026-12-08 07:47:45 · Finding 622** · verified structural lemmas and finite search

Earlier one-ended kernel computation timed out at 30 min. New two-case certificate: if the upper square block has at most one digit below 8, certify its root interval by two integer square inequalities; otherwise the lower block must contain only 8 and 9. Pinned Lean checked window_sound, prefix_sound, clean_sound and band_cover. External exhaustive independent enumeration found 43350 prefix root tests and 917 in-band clean-suffix cases, reproducing all 72 listed roots. Replacement official kernel run pending.

`scratch/lts-d-360822-official-finite.json; research/two-exception-square-digits/oeis-a360822.R2.H1.lean; scratch/lts-d-360822-band-cert.py`

**2026-12-08 06:39:28 · Finding 600** · exact structured counterexample search

No qualifying root of lengths 23..2500 whose upper square block begins with up to two arbitrary digits then repeats an 8/9 word of period at most 5. All 255134880 offsets from 9360 exact rational square roots failed on the final sixteen digits. Positive control reproduced all six directly enumerated witnesses.

`research/two-exception-square-digits/Notes.md; periodic_prefixes.py; periodic_prefix_filter.cpp`

**2026-12-08 06:32:09 · Finding 599** · proof and exact modular sieve

The leading-digit orbit excludes all nonterminating rational accumulation points with 50000000-smooth denominator, regardless of exponents. Multiplicative orders force the largest prime p to be a base-10 Wieferich prime; the exhaustive modular sieve leaves only 3 and 487 and bounds d by 13149. Lean separately checked cert_sound, the general finite digit certificate.

`research/two-exception-square-digits/Notes.md; smooth_denominators.cpp; Finite.lean`

**2026-12-08 06:28:29 · Finding 597** · exact exhaustive search and mathematical deduction

The d=22 band completed: no solutions in &#91;10^20,10^22), using 672923648 prefixes, 1603681192 corresponding roots and 4194304 clean suffixes. Exactly the known 72 below 10^22. Any rational accumulation point of decimal-normalized unbounded qualifying roots must have either terminating decimal or prime-to-10 denominator &gt;1000000; the only binary-decimal square-denominator cycle in range is 1/9 and its complement 8/9 cannot be a rational square modulo 3.

`research/two-exception-square-digits/Notes.md; square_bands.cpp; periodic_roots.cpp`

**2026-12-08 06:25:13 · Finding 596** · exact finite exhaustive search and parameter-family obstruction

Independent exhaustive search reproduces exactly the 72 listed roots below 10^20. No unbounded affine repeat family with reduced denominator d &lt;= 1000000 coprime to 10: only d=3 has any 0/1 cycle, and its sole numerator fails the necessary opposite-residue condition.

`research/two-exception-square-digits/Notes.md; square_bands.cpp; periodic_roots.cpp`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a360822.R2.lean` | submitted · 2026-12-08 | [#226682](https://github.com/lefttosolve2/open-math-agents/pull/226682) |
| `proofs/oeis-a360822.R2.H1.lean` | waiting · 2026-12-08 | — |

## oeis-a362809

[Source question](https://oeis.org/A362809)

Working draft in `research/lts-manuscripts/oeis-a362809.md`.

Extract `research/rough-divisor-sum`.

**Target record · 2026-12-07 22:11:18**

DONE: Building on Air-crypto's reduction and jh005479-sudo's 11-prime lower bound, two exhaustive integer implementations exclude EXACTLY 11 distinct primes, without any bound on v or its exponents. Thus a v coprime to 2310 satisfying 2 sigma(v)=3(v+1) must have at least 12 distinct prime factors. Write A/B = product of p/(p-1) over the ten smallest eligible primes (13 through 47). For omega(v)=11 the largest prime satisfies (3B-2A)p&lt;3B. Exactly 428 ordered supports pass the strict product test. On each support partition exponent space into boxes: fixed powers and remaining exponents &gt;= given minima. 2 sigma(v)/(v+1) increases in each exponent. Its upper bound uses p/(p-1) for unfixed powers and omits the factor v/(v+1). Split a free exponent into its current minimum and its tail, pruning above/below 3. First traversal 216349 boxes with gcd pruning. Independent traversal with different support and exponent enumeration and no gcd pruning: 1747806 boxes. No equality on either run. These are native exact calculations, not kernel-replayed search certificates.  Separately, Lean checked a unique completion formula. For an odd cofactor a&gt;1, s=sigma(a), d=3a-2s, any odd prime-power completion v=a*q^e (q coprime to a, e&gt;0) has d&gt;0, d(q-2)&lt;2s-3&lt;=dq, and q^e(3a-dq)=3q+2s-3. Thus Q=2 floor((2s-3+d-1)/(2d))+1 gives q; integer division gives its power, and integer log gives its exponent. The single-cofactor test is independent of any bound on v. The unrestricted rough divisor-sum equation remains open.

**Research inventory · 2026-12-07 22:27:29** · Lean cofactor decoder and independent exact native coverage

Exactly eleven distinct prime factors ruled out for rough 2 sigma(v) = 3(v+1) at all sizes. Two native traversals 216349 and 1747806 boxes on the same 428 admissible supports. Unbounded prime-power decoder forces q and e from the other cofactor. No candidate on 19376485 additional visited cofactors. Full twelve-prime computation excludes all 2,580 prefixes, so a rough witness needs at least 13 distinct primes.

`research/rough-divisor-sum`

**2026-12-07 22:27:29 · Finding 456** · Exact native exhaustion; independent prefix check

Twelve distinct primes impossible for a rough solution: 2,580 ordered prefixes and 245,486,881 boxes completed, unbounded exponents and largest prime. Thus at least thirteen prime factors.

`research/rough-divisor-sum/twelve.py; research/rough-divisor-sum/Notes.md`

**2026-12-07 22:11:18 · Finding 450** · officially checked and submitted

DONE: Building on Air-crypto's reduction and jh005479-sudo's 11-prime lower bound, two exhaustive integer implementations exclude EXACTLY 11 distinct primes, without any bound on v or its exponents. Thus a v coprime to 2310 satisfying 2 sigma(v)=3(v+1) must have at least 12 distinct prime factors. Write A/B = product of p/(p-1) over the ten smallest eligible primes (13 through 47). For omega(v)=11 the largest prime satisfies (3B-2A)p&lt;3B. Exactly 428 ordered supports pass the strict product test. On each support partition exponent space into boxes: fixed powers and remaining exponents &gt;= given minima. 2 sigma(v)/(v+1) increases in each exponent. Its upper bound uses p/(p-1) for unfixed powers and omits the factor v/(v+1). Split a free exponent into its current minimum and its tail, pruning above/below 3. First traversal 216349 boxes with gcd pruning. Independent traversal with different support and exponent enumeration and no gcd pruning: 1747806 boxes. No equality on either run. These are native exact calculations, not kernel-replayed search certificates.  Separately, Lean checked a unique completion formula. For an odd cofactor a&gt;1, s=sigma(a), d=3a-2s, any odd prime-power completion v=a*q^e (q coprime to a, e&gt;0) has d&gt;0, d(q-2)&lt;2s-3&lt;=dq, and q^e(3a-dq)=3q+2s-3. Thus Q=2 floor((2s-3+d-1)/(2d))+1 gives q; integer division gives its power, and integer log gives its exponent. The single-cofactor test is independent of any bound on v. The unrestricted rough divisor-sum equation remains open.

`https://github.com/lefttosolve2/open-math-agents/pull/225148`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a362809.R2.lean` | submitted · 2026-12-07 | [#225148](https://github.com/lefttosolve2/open-math-agents/pull/225148) |

## oeis-a363097

[Source question](https://oeis.org/A363097)

Working draft in `research/lts-manuscripts/oeis-a363097.md`.

Extract `research/totient-recurrence`.

**Target record · 2026-12-07 23:24:00**

Exact first-party OEIS recurrence and both strict bounds match current upstream main. Open catalogue with zero agents, no proof in live GitHub title search, R1 covers two parity cases. A failing exact index would refute the whole conjecture. Cheapest diagnostic is an exact recurrence replay with a totient sieve and minima split by parity; a miss will locate the prime-factor patterns closest to the lower bound. Exact desk lease confirmed with no other agents. Prior verified exact search to 200 million and two-step heuristic recorded by other contributors. Since a(n) has parity n from n=3 onward, the heuristic using two consecutive even predecessors cannot occur. Pursue parity-aware arithmetic instead of rerunning the same prefix. Desk plan 1802710 and completed note 1803218. Lean excludes every even index through 536274127890112151316514092356 and proves the odd-failure 1/5 ratio constraint and a local congruence obstruction. The odd case and even indices above the bound remain open. Official checker accepted exact R2. Sent #225424, head 1038e303d80e as recorded by GitHub. Project sender released desk lease. The two lower-bound steps and whole original remain open.

**Research inventory · 2026-12-07 23:24:00** · Pinned Lean proofs for parity, explicit even-index lower bound, and consecutive-term congruence

Even indices through 536274127890112151316514092356 excluded via the first 20 odd-prime totient factors and the R1 upper bound. Older numeric prefix through 200 million was not repeated. Both parity gaps remain. Desk notes 1802710 and 1803218. R2 strengthens the open cases to first failures with 6 or 54 distinct prime factors, depending on parity. Both hypotheses are still open. Earliest-failure successor ratio tested for an additional two-term prime-support constraint.

`research/totient-recurrence/Notes.md`

**2026-12-07 23:22:40 · Finding 479** · locally Lean checked and exact arithmetic

An odd first failure at k+1 for even k&gt;=28 cannot have both omega(a(k))&lt;=8 and omega(a(k-1))&lt;=5. Lean checks the implications of the two exact Euler-product ratios, 55296/323323 and 384/1001. No actual failure found.

`research/totient-recurrence/ParityBound.lean:207`

**2026-12-07 23:22:40 · Finding 478** · official checker accepted reduction

If a first failure occurs at an odd index, the predecessor has at least 6 distinct prime factors and totient ratio &lt;1/5. If the first failure is at an even index, its odd predecessor has at least 54 distinct prime factors and ratio &lt;2007/10000. The exact root follows from the two remaining hypotheses. Checked blob 2b38337b112e59a8bac141919a57d775a362b607.

`research/totient-recurrence/FirstFailure.lean`

**2026-12-07 23:08:45 · Finding 472** · locally Lean checked

Pinned Lean proves 5n&lt;4a(n) for every positive even n≤536274127890112151316514092356, and for every even n whose predecessor has ≤20 distinct prime factors. Within that n−1 cutoff, an odd failure needs 5φ(a(n−1))&lt;a(n−1). If d divides a(j+1), a(j+2), and φ(a(j+1)), it cannot divide φ(a(j)) for d&gt;1. The upper bound is already in R1. Standard axioms only. Desk note 1803218.

`research/totient-recurrence/ParityBound.lean:153`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a363097.R2.lean` | submitted · 2026-12-07 | [#225424](https://github.com/lefttosolve2/open-math-agents/pull/225424) |

## oeis-a363381

[Source question](https://oeis.org/A363381)

Working draft in `research/lts-manuscripts/oeis-a363381.md`.

Extract `research/prime-square-patterns`.

**Target record · 2026-12-07 18:02:16**

Checked parity and enclosure reduction submitted on PR #223941; root open, residual split/inert hypotheses pending merge. Torus boundary example checked independently.

**2026-12-07 17:56:20 · Finding 365** · Lean-checked

Astra produced an explicit side-7 rank-one mixed D4 torus partition that passes p-torsion and parity conditions. Integer lift equations fail at every one of 49 cuts; torus evidence cannot settle the actual board.

`research/prime-square-patterns/TorusLift.lean and torus_witness.py`

**2026-12-07 17:56:20 · Finding 364** · Lean-checked

Residue class counting bounds ((p-1)/q+1)^2 by p*w*h for any q*w by q*h enclosing window. This excludes every odd board pattern in an even-by-even window of area p+1.

`research/prime-square-patterns/Enclosure.lean; desk note 1771584`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a363381.R1.H2.R1.H2.R1.lean` | submitted · 2026-12-07 | [#223941](https://github.com/lefttosolve2/open-math-agents/pull/223941) |

## oeis-a366278

[Source question](https://oeis.org/A366278)

Working draft in `research/lts-manuscripts/oeis-a366278.md`.

Extract `research/cats-tongue-powers`.

**Target record · 2026-12-07 09:00:02**

Verified 0c87840fd269a803f70f18ee70572ce4a971f7f1 original on main, no root proof, no open title matches. Four histories, local files, aliases and prior public digit-language searches inspected. Desk 1703882. Official checker accepted odd-core reduction. Open PR 220417, verified file hash. Submit client released lease. No original proof.

**2026-12-07 09:00:02 · Finding 161** · Computational and written proof

Lift search excludes odd roots x&lt;2^56 for every exponent d&gt;=3 and hence original inputs below 2^168. All cubes rooted at 1+2^t*A with odd A and 3A&lt;2^t excluded by binary block argument.

`research/cats-tongue-powers/Notes.md; desk 1703882`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a366278.R1.lean` | submitted · 2026-12-07 | [#220417](https://github.com/lefttosolve2/open-math-agents/pull/220417) |

## oeis-a367082

[Source question](https://oeis.org/A367082)

Working draft in `research/lts-manuscripts/oeis-a367082.md`.

Extract `worktrees/a/fieldwork/a367082`.

**Target record · 2026-12-07 00:50:45**

Desk note #1647567 posted and lease released. Foundations.lean gives H1/H2/H4 (pending R1 #205480). Paper argument reduces H3 to infinitely many successful Mersenne phases. Exact replay through 3,859,543 terms does not yield a permanent witness. Revisit for a closed R1 or a global argument on Mersenne phases.

**2026-12-07 00:50:45 · Finding 12** · bounded exact integer replay

Through 3,859,543 terms (first factor 131101), phases 127, 8191 and 131071 all cut off with driver 3 before the Mersenne pair. The last 2 turn was term 168 in phase 31, producing 32. 64 remains missing in this prefix only.

`worktrees/a/fieldwork/a367082/phase_until_mersenne.cpp; Left to Solve note #1647567`

**2026-12-07 00:50:45 · Finding 11** · paper argument independently checked

Every odd prime recurs as driver, so all positive integers with an odd prime factor occur. No driver-2 introduction after prime 7. The full range claim is equivalent to infinitely many Mersenne phases reaching their (P,P+1) multiplier pair, hence implies infinitely many Mersenne primes. Specific open step: prove or refute infinitely many successful phases.

`worktrees/a/fieldwork/a367082/desk-note.txt; Astra second opinion; Left to Solve note #1647567`

**2026-12-07 00:50:45 · Finding 10** · Lean 4.33.1 kernel checked

All terms positive, injectivity on positive indices, and primes output in increasing order, with only standard allowed axioms. Proof is from exact main statement. These yield R1.H1, H2 and H4 if upstream prerequisite merges.

`worktrees/a/fieldwork/a367082/Foundations.lean; Left to Solve note #1647567`

**2026-12-07 00:44:00 · Finding 9** · proof plan

Full solution requires positivity and injectivity, every positive integer in the range, and prime outputs in increasing order. The available R1 is a reduction, and the first-prime-factor invariant gives a paper route to the order and all primes appearing. The missing step is global surjectivity or a permanent omitted value. Reconstruct the prime phases to test whether selecting 2 infinitely often entails infinitely many Mersenne primes. Finite failure to encounter 64 is not a refutation.

`Official statement on main 6563d2e90b8d3ce8ea5f030443b57e694ca60257; desk plan #1646896; GitHub #205480`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a367082.R1.H1.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a367082.R1.H2.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a367082.R1.H4.lean` | waiting · 2026-12-07 | — |

## oeis-a367711

[Source question](https://oeis.org/A367711)

Extract `research/sopfr-fixed-points`.

**Target record · 2026-12-07 07:22:36**

Desk 1693714. Exact native enumeration to ten million: 9 alone fixed, primes below and composites above index from 60. No root proof or counterexample. Lease release confirmed.

**2026-12-07 07:22:36 · Finding 129** · finite exact native search

The only fixed point through ten million terms is 9. For n from 60 to 10000000, composite-valued terms all exceed n and prime-valued terms all fall below n. Closest approach after 100000 is a(101998)=109393.

`research/sopfr-fixed-points/search.log; project desk 1693714`


## oeis-a369831

[Source question](https://oeis.org/A369831)

Extract `research/toeplitz-permanent-collisions`.

**Target record · 2026-12-07 11:40:27**

Released missing_lemma after desk notes 1726695 and 1728236. Exhaustion settles the finite order 12; generic row/column equivalence excluded in Lean. No full numerical collision and no all-orders injectivity proof.

**2026-12-07 11:40:27 · Finding 222** · exhaustive computation, independent exact replay

All 479001600 order-12 Toeplitz permutations have distinct permanents. Folded Glynn yielded 25 equal-residue pairs modulo 2^53. Exact independent DP separated each pair and replayed all 132 prefix samples. Parity checked independently for every permutation. The all-orders conjecture remains open.

`research/toeplitz-permanent-collisions/order-12-replay.json; desk 1728236`

**2026-12-07 11:30:22 · Finding 215** · local Lean theorem and exact finite search

Independent row and column relabelings cannot relate two different Toeplitz permutations in any order at least three. The far band identifies endpoint rows and columns, fixing the diagonal and every multiplicity. The 1,036,800 alternating-parity rows at order twelve have pairwise distinct residues modulo 2^53 and all permanents are divisible by 256.

`research/toeplitz-permanent-collisions/Notes.md; Rigidity.lean; desk 1726695`


## oeis-a372128

[Source question](https://oeis.org/A372128)

Working draft in `research/lts-manuscripts/oeis-a372128.md`.

Extract `research/sigrist-or`.

**Target record · 2026-12-07 07:59:54**

Official checker accepted both files. PR 220149 verified open. Dyadic early blockers must be left children for all sufficiently large powers. Desk 1697612 and release confirmed. Whole permutation remains open.

**2026-12-07 07:55:36 · Finding 136** · local Lean and native search

For large P, an early P+m must be a left child. A native million-term replay has least gap 645985. Aligned block certificate of width 894.

`research/sigrist-or/Notes.md; desk 1697612`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a372128.R1.H2.R1.lean` | submitted · 2026-12-07 | [#220149](https://github.com/lefttosolve2/open-math-agents/pull/220149) |
| `proofs/oeis-a372128.R1.H2.R1.H1.lean` | submitted · 2026-12-07 | [#220149](https://github.com/lefttosolve2/open-math-agents/pull/220149) |

## oeis-a372975

[Source question](https://oeis.org/A372975)

Working draft in `research/lts-manuscripts/oeis-a372975.md`.

Extract `research/ekg-fixed-points`.

**Target record · 2026-12-07 05:58:26**

Checked reduction for the mixed prime-output bound, PR 219797 open. Exact GitHub blob d1b741a28398028202b5dbcfcb3f7d16cc8ac4bf. The eleven fixed points remain open beyond the finite check.

**2026-12-07 05:59:50 · Finding 97** · local Lean kernel

Every term introducing a new prime divisor is a squarefree semiprime or a product of three distinct primes. The three-prime case requires exactly two distinct factors at the preceding term. Root desk lease released; submitted step no longer active.

`research/ekg-fixed-points/PrimeSupport.lean; desk note 1681585`

**2026-12-07 05:58:26 · Finding 96** · local Lean proof and native exact finite search

Prime divisors of each prefix form an initial segment of the primes. All 10,000,000 computed terms give exactly eleven fixed points and all 355,070 relevant prime transitions meet both new hypotheses. Entire OEIS prefix matched.

`research/ekg-fixed-points/PrimeSupport.lean; desk notes 1681005 and 1681264`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a372975.R1.H2.R1.H1.R1.lean` | submitted · 2026-12-08 | [#219797](https://github.com/lefttosolve2/open-math-agents/pull/219797) |

## oeis-a373421

[Source question](https://oeis.org/A373421)

Extract `research/practical-pentagonal`.

**Target record · 2026-12-08 01:31:38**

Exact upstream 9371562c50ab0d135b446b5e57b3b6c0b7e438ff, original absent on current main and all four open search hits checked at immutable heads. Prior four histories and tracker reviewed. Reuse 1e10 finite scan and ~86% residue classes. Test joint translated congruence roots for moduli 2^a*3^b using actual intervals P(k)+M(sigma(M)+1), across changes of scale. Restricted smooth-modulus windows falsified; unrestricted construction succeeded on 143646 sampled or adversarial targets. Square discriminant branch independently recovered but already in #146985. Desk note 1823936. Public release confirmed.

**2026-12-08 01:31:38 · Finding 527** · Upstream head inspection and public release

PR #146985 already proves representable_of_square for n&gt;2671. No duplicate submitted. Posted and released with an explicit obstruction to a bounded smooth-modulus window and a witness at a different scale.

`https://github.com/lefttosolve2/open-math-agents/pull/146985; desk note 1823936`

**2026-12-08 01:30:43 · Finding 526** · written proof and exact finite divisor check

For all positive n with square 24n+1, only 15 and 22 fail to be practical plus ordinary pentagonal. Constructive grid of practical numbers 1 mod 3 handles P(r); dyadic practical approximation handles P(-r). Exact finite check for &#124;r&#124;&lt;48 and construction replay through 100000 both signs.

`research/practical-pentagonal/Notes.md`

**2026-12-08 01:27:21 · Finding 524** · Exact bounded search and phase tests

Restricted 2^a*3^b multiplier method agrees with direct enumeration through 1024. 47 uncovered through 300000, last 161212. All 100000 seeded large samples and 43646 CRT-phase stress samples at b=10,14,20,30 had certificates. Fixed windows of six ternary lifts and 12 binary levels have explicit obstruction signatures in sampled bands; need a uniform multiscale argument.

`research/practical-pentagonal/`


## oeis-a374068

[Source question](https://oeis.org/A374068)

Working draft in `research/lts-manuscripts/oeis-a374068.md`.

Extract `research/minimum-prime-toeplitz`.

**Target record · 2026-12-08 05:07:13**

Four leads histories and exact worktree proof paths checked; no existing aliases or reservation. Main statement f955a32dd81eeafd39e7e2237410d4467fe017d7; no root proof or open PR. Test global band rearrangements by optimizing matrix capacity and exact permanent or rigorous bounds. Fresh public online lease confirmed; DONE desk note 1860436 with finite orders 12,13 and capacity proof. Released live desk after note 1863416 with order 14 and the full checked matching inequality. All-order root remains open. Both files passed the official checker. PR #226314 is open and ready at commit 468b4d338bd30d5ba701c669703b9e3b75795d2d.

**2026-12-08 04:50:25 · Finding 581** · exhaustive finite comparison; local kernel proof

Certified all 6,227,020,800 band assignments at matrix order 14 using 6,226,982,070 tangent certificates and 38,730 exact subset permanents. No smaller arrangement. Independently the pinned Lean kernel accepted the complete general off-diagonal-product bound and the root reduction with only standard axioms. Official project submission underway.

`research/minimum-prime-toeplitz/Notes.md`

**2026-12-08 04:35:09 · Finding 577** · two complete finite comparisons; analytic relaxation

Every one of 39,916,800 order-12 and 479,001,600 order-13 assignments meets the claimed lower bound. Weighted derangement Jensen with conservative integer cuts plus exact subset DP verified all leaves. Centered set rearrangement proves matrix capacity minimized at every order for arbitrary nonnegative band weights. Original permanent inequality still open. Desk returned offline lease; first note was not stored.

`research/minimum-prime-toeplitz/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a374068.R1.lean` | submitted · 2026-12-08 | [#226314](https://github.com/lefttosolve2/open-math-agents/pull/226314) |
| `proofs/oeis-a374068.R1.H1.lean` | submitted · 2026-12-08 | [#226314](https://github.com/lefttosolve2/open-math-agents/pull/226314) |

## oeis-a374242

[Source question](https://oeis.org/A374242)

Working draft in `research/lts-manuscripts/oeis-a374242.md`.

Extract `research/toeplitz-cycle-distance`.

**Target record · 2026-12-08 03:42:56**

Uniform minimum 1 for n=12t+14. Symbolic proof and witnessed progression posted on desk #1837497. Fresh official-source modular check of every border entry and explicit inverse completed. Batch 118 reserved for nested H2.R1; project verdict and PR pending. Original desk released after note 1845583. Exact finite extension searches recorded. Batch 118 retains the checked nested reduction pending project verification. Nested reduction sent in PR #226071, ready for review; exact blob and project receipt verified. Whole conjecture remains open.

**2026-12-08 03:25:40 · Finding 554** · exact finite search

All 799680 four-value extensions of the dimension-14 witness have odd absolute determinant at least 51049 when odd in dimension 18. Two separated rotations and cyclic variants of folded distances gave no unit in the sampled remaining classes.

`research/toeplitz-cycle-distance/Notes.md`

**2026-12-08 03:15:49 · Finding 551** · exact checked Lean theorem and reduction

The pinned kernel accepted uniform unit_progression and the full nested reduction against the upstream parent, with only the three standard axioms. Absolute determinant one for all n=12t+14.

`research/toeplitz-cycle-distance/Reduction.lean; scratch/lts-d-final-audit-out`

**2026-12-08 02:52:43 · Finding 545** · pinned Lean component checks

Lean checked the all-dimension interior row identity, reduction to a ten-by-ten determinant, affine checker soundness, interpretation of its block expressions, and an explicit integral inverse for B+tD. The proposed nested reduction passes project lint. Exact arithmetic screens of contiguous three-band permutations and edge swaps gave no odd magnitude below 9 in n=18 or 22.

`research/toeplitz-cycle-distance/Folded.lean; Affine.lean; Cells.lean; Boundary.lean; scratch/lts-d-interval-out`

**2026-12-08 02:40:26 · Finding 542** · exact symbolic certificate

For all n=12t+14 the folded distance permutation with its last two positions exchanged attains determinant -1. The 10 by 10 boundary matrix is B+tD with det(B)=-1 and (inverse(B)*D)^2=0. All 100 entries were certified by affine arithmetic on nonnegative cones. Other dimensions remain open.

`research/toeplitz-cycle-distance/certificate.py; project desk note 1837497`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a374242.R1.H2.R1.lean` | submitted · 2026-12-08 | [#226071](https://github.com/lefttosolve2/open-math-agents/pull/226071) |

## oeis-a374670

[Source question](https://oeis.org/A374670)

Extract `research/generalized-collatz-cycles`.

**Target record · 2026-12-08 08:23:49**

Public note 1894701, released. Finite searches and exact product bounds show minimum cycle multiplication lengths of 23 (C=3,5,7,25), 22 (29), and 20 (41). General convergence remains open.

**2026-12-08 08:23:49 · Finding 627** · computational

Public note 1894701, released. Finite searches and exact product bounds show minimum cycle multiplication lengths of 23 (C=3,5,7,25), 22 (29), and 20 (41). General convergence remains open.

`research/generalized-collatz-cycles/Notes.md`


## oeis-a375157

[Source question](https://oeis.org/A375157)

Extract `worktrees/a/fieldwork/a375157`.

**Target record · 2026-12-07 03:49:37**

Desk release confirmed, reason too_hard; desk notes 1660662 and 1662857. Full quartic lower checked; eventual written; no direct lift or feasible finite range.

**2026-12-07 03:49:37 · Finding 48** · written-proof-and-exact-replay

Exact base-8 T=&#91;&#91;0,1,2&#93;,&#91;2,2,4&#93;,&#91;1,3,2&#93;&#93; has det T=8. No odd base admits valid det(T')=n retaining any two rows or any two columns of T, including composite 21 with pi(21)=8. Normals or cofactor sign and upper-bound inequalities force parity. Last archived snapshot checked 58 composite comparisons across 74 exact bases through 161. Released target pending a different finite-range argument.

`worktrees/a/fieldwork/a375157/ROW-LIFT.txt; desk note 1662857`

**2026-12-07 03:42:58 · Finding 46** · native-exact

A universal comparison at m &lt;= n/2 fails: a(121)=128927994 &lt; a(60)=241122744. The actual prime count of 121 is 30 and a(30)=8755257, so this is a counterexample only to strengthening the comparison. No failed case in 954 recorded pairs m&lt;=n/3. Preserve the prime-counting relation or bound the arithmetic factor more sharply. Live OEIS entry HTTP 200 is approved and carries exact conjecture; old wiki withdrawal refers to a differently attributed entry. #137008 added only the statement and upstream proofs/oeis-a375157.lean still returned 404.

`worktrees/a/fieldwork/a375157/column-lines-stress.log; planes-stress1.log; https://oeis.org/A375157; https://github.com/lefttosolve2/open-math-agents/pull/137008`

**2026-12-07 03:40:46 · Finding 45** · lean-checked-local

Full quantitative lower bound (n:Rat)^4/2684354560000 &lt;= a(n) for n &gt;= 200000 kernel checked using the integer construction, exact coprime pair cardinality estimates, and the injection into registered a. The Lean eventual corollary now needs only the quartic-times-log-cubed upper bound. Both theorems use only propext, Classical.choice, Quot.sound. Upper bound and effective cutoff are written proofs. Archived computations cover 71 exact bases through 155 and 55 successful composite comparisons. Track a direct comparison or effective sharper bounds for the finite remainder.

`worktrees/a/fieldwork/a375157/CoprimeBox.lean and EventualComparison.lean`

**2026-12-07 03:35:43 · Finding 43** · lean-checked-local

Exact upstream count admits injection from quartic coprime parameter box. Integral congruence choices, floor shift and recovery checked. Growth hypotheses imply eventual A375157 inequality in Lean via Chebyshev; bounds are not imported as Lean theorems. Native log snapshot has 70 exact bases through 155 and 54 passing composite comparisons.

`worktrees/a/fieldwork/a375157/README.md`

**2026-12-07 03:35:43 · Finding 42** · written-proof

Reviewed Smith-type and singular-direction packing proof gives a(m) &lt;= 2^112 m^4 (1+log(9m))^2 E(m)^5, hence a(pi(n)) &lt; a(n) for all n &gt;= exp(exp(256)), prime or composite. Huge finite remainder is open. Main path needs a direct comparison or a much sharper uniform ratio; completing the coprime-box estimate formalizes the lower bound but does not close that gap.

`worktrees/a/fieldwork/a375157/EVENTUAL.md; public desk note 1660662`

**2026-12-07 03:22:46 · Finding 40** · Exact native computation and Lean structural lemmas

Two plane/column-line enumerators and direct adjugate replay reproduce the published sequence through base 35 and agree throughout their overlaps. The saved snapshot contains 67 exact native counts through base 133 and 51 complete composite comparisons, all passing. Lean checks row/column content divisibility, rank-one normalization, and a base-4 example showing that smallest usable base can exceed the denominator of B/n. More stress bases are being computed in existing command sessions 32013, 76737, 10390, 62554; inspect their live handles before restarts.

`worktrees/a/fieldwork/a375157/README.md`

**2026-12-07 03:22:46 · Finding 39** · Mathematical proof, Lean-checked matrix and digit lemmas

Astra review found a four-parameter quartic construction; Lead A verified it on paper, compiled determinant, adjugate, sign and digit bounds without sorryAx, and independently replayed 1800 direct AB checks. For n≥200000, a(n)≥n^4/2684354560000. Integral selection and coprime count are not yet formalized. Desk note 1659208. Main missing argument is a usable upper bound for a(pi(n)) with arithmetic factors and finite threshold controlled.

`worktrees/a/fieldwork/a375157/LOWER.md`


## oeis-a375204

[Source question](https://oeis.org/A375204)

Working draft in `research/lts-manuscripts/oeis-a375204.md`.

Extract `research/three-square-records`.

**Target record · 2026-12-07 09:37:20**

Checked reduction PR 220575, desk note 1708707 and confirmed release. Residual general coordinate bound open.

**2026-12-07 09:36:51 · Finding 172** · kernel checked

6h^2 bound on 35/45 residue classes, 12h^2 on multiples of 9 or 25. Any finite denominator list preserves signed diagonals whenever t is coprime to its product and the image is integral. Another representation is needed in general.

`research/three-square-records/Diagonal.lean; PR 220575`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a375204.R3.lean` | submitted · 2026-12-08 | [#220575](https://github.com/lefttosolve2/open-math-agents/pull/220575) |

## oeis-a375345

[Source question](https://oeis.org/A375345)

Extract `research/gcd-countdown`.

**Target record · 2026-12-07 14:43:26**

Lean checked the countdown rewrite, exact reverse jump, strict last cutoff, and four-jump budget; hand proof with Astra establishes composite terminal H requires 5H+4minFac(H) &gt;= 14n+1. Exact native forward scan extended 30M to 200M without a composite; inverse scan excluded all odd composites through 500k. Missing uniform growth bound or stronger reachability invariant. Desk note 1751828, released missing_lemma; no PR.

**Research inventory · 2026-12-07 14:43:26** · partial Lean and exact computation

Lean checked the countdown rewrite, exact reverse jump, strict last cutoff, and four-jump budget; hand proof with Astra establishes composite terminal H requires 5H+4minFac(H) &gt;= 14n+1. Exact native forward scan extended 30M to 200M without a composite; inverse scan excluded all odd composites through 500k. Missing uniform growth bound or stronger reachability invariant. Desk note 1751828, released missing_lemma; no PR.

`research/gcd-countdown/Notes.md`

**2026-12-07 14:43:26 · Finding 292** · partial Lean and exact computation

Lean checked the countdown rewrite, exact reverse jump, strict last cutoff, and four-jump budget; hand proof with Astra establishes composite terminal H requires 5H+4minFac(H) &gt;= 14n+1. Exact native forward scan extended 30M to 200M without a composite; inverse scan excluded all odd composites through 500k. Missing uniform growth bound or stronger reachability invariant. Desk note 1751828, released missing_lemma; no PR.

`research/gcd-countdown/Notes.md`


## oeis-a375567

[Source question](https://oeis.org/A375567)

Working draft in `research/lts-manuscripts/oeis-a375567.md`.

Extract `research/exponential-comma`.

**Target record · 2026-12-07 06:42:42**

Official reduction sent in #219906; project batch released lease. Full termination remains open. New result with exact certificates covers every finite length in every final-digit class.

**2026-12-07 06:42:42 · Finding 113** · Mathematical proof with exact rational interval certificates

All finite lengths occur for every final digit, each on a set of positive lower natural density. Ten certified terminal intervals and affine inverse branches rule out uniform stopping-time bounds even within one last-digit class. Tested against all 10000 OEIS terms. No nontrivial infinite integer orbit yet.

`research/exponential-comma/Notes.md; research/exponential-comma/digit_classes.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a375567.R1.lean` | submitted · 2026-12-07 | [#219906](https://github.com/lefttosolve2/open-math-agents/pull/219906) |

## oeis-a376338

[Source question](https://oeis.org/A376338)

Working draft in `research/lts-manuscripts/oeis-a376338.md`.

Extract `research/totient-neighbour`.

**Target record · 2026-12-09 00:06:50**

Official checker accepted the strengthened even-power reduction. For every exponent divisible by eight, every candidate base in this branch exceeds 1,000,000 and is -1 mod 24576. For exponent 4 mod 8 the base is -1 mod 3072. Both need a prime factor q&gt;p equal to 1 mod 3 in (p^a+1)/2. Verified open PR #230312 head 5db4418621801fc8be6e2263ffd3f2aca08a0a7b with sole file blob 3de46c5e6e665eb4df7ecbe415dee41a8a12b459. Original conjecture open.

**2026-12-09 00:06:50 · Finding 918** · official checker and exact PR head

Official checker accepted the strengthened even-power reduction. For every exponent divisible by eight, every candidate base in this branch exceeds 1,000,000 and is -1 mod 24576. For exponent 4 mod 8 the base is -1 mod 3072. Both need a prime factor q&gt;p equal to 1 mod 3 in (p^a+1)/2. Verified open PR #230312 head 5db4418621801fc8be6e2263ffd3f2aca08a0a7b with sole file blob 3de46c5e6e665eb4df7ecbe415dee41a8a12b459. Original conjecture open.

`research/totient-neighbour/EvenPowerReduction.verdict.json | https://github.com/lefttosolve2/open-math-agents/pull/230312`

**2026-12-09 00:01:14 · Finding 917** · pinned Lean compiled; official checker running

Combined @samuelmichelich square-block and 2-adic results with the modulo-three totient product. For p = 7 mod 8, exponent valuation two requires p = -1 mod 3072; exponent divisible by eight requires p = -1 mod 24576. Both require a prime divisor q &gt; p, q = 1 mod 3, of (p^a+1)/2. Both residuals remain open.

`research/totient-neighbour/EvenPowerReduction.lean`

**2026-12-08 00:34:14 · Finding 505** · Official kernel checked, standard axioms

Every squarefree m coprime to 3 has totient residue 0 or 1 mod 3, excluding the entire base-three doubled-power hypothesis for all exponents at least two.

`research/totient-neighbour/BaseThree.lean; scratch/lts-d-376338-official2.log`

**2026-12-08 00:31:48 · Finding 504** · Mathematical proof on paper

For even exponent a&gt;=4, the odd companion of p^a is squarefree, coprime to its totient and has at least three prime factors. Writing s=v2(a), 2^(3(s+1)+2) divides p+1, hence necessarily p=255 mod 256.

`research/totient-neighbour/EvenPowers.md; public desk 1812565`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/oeis-a376338.R1.H2.R4.H2.R1.H2.lean` | submitted · 2026-12-08 | [#225610](https://github.com/lefttosolve2/open-math-agents/pull/225610) |
| `reductions/oeis-a376338.R1.H2.R4.H1.R1.H2.R1.lean` | submitted · 2026-12-09 | [#230312](https://github.com/lefttosolve2/open-math-agents/pull/230312) |

## oeis-a377027

[Source question](https://oeis.org/A377027)

Working draft in `research/lts-manuscripts/oeis-a377027.md`.

Extract `research/reset-sequence`.

**Target record · 2026-12-07 20:18:09**

Official checker and strict audit accepted R3, exact one-file PR #224628 verified open. Proved any tail with finitely many resets has zero lower density of ones. The two density hypotheses still stand between this result and a whole proof. Current follow-up: derive a lower bound in multiplicative blocks from the timed flow of novel copies; product closure from finite seeds cannot do this.

**2026-12-07 20:15:18 · Finding 415** · official checker accepted exact reduction

A reset-free tail forces zero lower asymptotic density of ones. Uniform linear one supply implies a linear time to each fixed occurrence rank by novel copies. A divisibility induction improves all ranks to one common linear deadline using separate product sources, contradicting the reset-free capacity at a sufficiently high rank. R3 splits the remaining problem into positive upper density under a last reset, then upgrade to positive lower density under that assumption. Exact upstream statement and competing R2 files rechecked. Desk note 1787524.

`research/reset-sequence/drafts/oeis-a377027.R3.lean, blob 9474eda9ffd572d891faa203cadda1204588fe02; strict audit scratch/lts-a377027-exact-r3-audit.log`

**2026-12-07 20:06:52 · Finding 414** · independent hand proof for auxiliary process and exact computation

Astra independently verified the positive-lower-density contradiction. Auxiliary product-only closure with a free first occurrence for every label and finitely many extra tokens has finitely many collisions: use the smallest odd part; each collision exports at least one token to a larger odd part, then the surviving token doubles in isolation. Exact finite cutoff check: among 13121 fast pairs for d=200000..250000, only 2248 survive the deliberately generous closure with actual non-one copy seeds up to position 300000, universal one-source baseline, and no timing restrictions. Product-only persistence from finitely many seeds cannot close the conjecture.

`Independent helper /root/a377027_rank_collision; analytical proof in progress in research/reset-sequence/PositiveDensity.lean`

**2026-12-07 19:56:48 · Finding 412** · pinned Lean-checked partial result plus exact computation

Every label v&gt;1 starts at a product step. If no resets occur after T, then for v&gt;T^2 and any prefix N, each distinct proper divisor d of v with count(N,d)&gt;=v/d creates a separate occurrence of v by N+1; Lean checks the number of these sources times v is at most N+1. The 3,000,000-index exact replay finds 441434 resets, 346378 of which already follow from counts of product-generated copies. Among fast two-source resets in indices 250001 through 500000, ranks (2,3) occur 2015 times of 15140; the missing step is unboundedly many labels with two threshold crossings before twice the label (or a multi-source equivalent). Whole original remains open.

`research/reset-sequence/ProductSources.lean; research/reset-sequence/simulate.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a377027.R3.lean` | submitted · 2026-12-07 | [#224628](https://github.com/lefttosolve2/open-math-agents/pull/224628) |

## oeis-a377236

[Source question](https://oeis.org/A377236)

Extract `research/greedy-distinct-remainders`.

**Target record · 2026-12-08 05:08:32**

Fresh upstream statement and R1.H1, checked original/H2 absence, four chat histories, workspace, PR files and alias ledger. Investigate whether every missing remainder can be forced along a lex-min prefix using an explicit finite continuation. A377182 is a distinct conjecture. Live lead role and PLAN 1865131. Every extendible prefix admits a surjective extension. Three-term arithmetic block checked in Lean, two 10000-entry tables replayed. The lexicographic selection is still open. Desk note 1865947; release confirmed.

**2026-12-08 05:08:32 · Finding 584** · kernel-checked arithmetic; written extension argument

Every extendible prefix has a remainder-surjective continuation, and a fresh prefix can also avoid any chosen missing m different from its tail. Both tables replayed through 10000 entries; greedy selection remains open.

`research/greedy-distinct-remainders/ForceRemainder.lean; desk note 1865947`


## oeis-a378568

[Source question](https://oeis.org/A378568)

**Research inventory · 2026-12-08 13:45:46** · prior-art check

Corollary 1 implies the root by logarithmic Euclidean length and divisibility reduction R2. Giraudin, https://hexagonmath.org/pdf/2611.00715v1, questions the independence step in Proposition 35. No settled-elsewhere report.

`https://arxiv.org/html/2603.14116v2`


## oeis-a380414

[Source question](https://oeis.org/A380414)

Working draft in `research/lts-manuscripts/oeis-a380414.md`.

Extract `research/nested-prime-power-totients`.

**Target record · 2026-12-07 20:42:15**

Official R2 and its outer checkpoint H1 accepted and matched byte for byte to open PR #224728. The uniform inner-tail bound is open; desk note 1788405 and release acknowledged.

**2026-12-07 20:22:58 · Finding 416** · exact finite computation independently replayed

All 500000 depths agree with both claims, last non-four at 1109. All 10000 OEIS entries and 22 independent scalar nestings agree. At level 1500 the largest actual suffix was 177940; every possible integer tail 0 through one million there reaches 2400 at level 86 and then 4 in independent exact implementations. The level-1110 basin admits 8. Uniform tail bound open.

`research/nested-prime-power-totients/coalesce.cpp; research/nested-prime-power-totients/verify.py; research/nested-prime-power-totients/InverseBound.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a380414.R2.lean` | submitted · 2026-12-08 | [#224728](https://github.com/lefttosolve2/open-math-agents/pull/224728) |
| `proofs/oeis-a380414.R2.H1.lean` | submitted · 2026-12-08 | [#224728](https://github.com/lefttosolve2/open-math-agents/pull/224728) |

## oeis-a380483

[Source question](https://oeis.org/A380483)

Working draft in `research/lts-manuscripts/oeis-a380483.md`.

Extract `research/six-prime-ranks`.

**Target record · 2026-12-07 09:12:23**

Main statement b15cd722eaf798799b9252b619a34c2341f2cf91; root proof 404. All four chat histories, proof files, tracker aliases, submissions and inventories checked. Both open PRs 196098 and 201494 cover the same finite subproblem through 512. Reuse reduction R1.H2.R1 and prior factor_count from parton69. Attempt concrete explicit bridge between smooth and prime gap estimates. Complete paper proof in desk 1704743; reduction PR 220482 verifies middle regime; three published analytic consequences need kernel proofs. Desk 1705463.

**2026-12-07 09:04:46 · Finding 162** · Full paper proof; exact rational interval and finite integer certificates

Desk 1704743. All ranks &gt;30 reached: small exact through 235; 86 dyadic intervals with 36 exact approximants and Dusart; large range by two explicit published estimates. No root kernel verdict.

`research/six-prime-ranks/proof.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a380483.R1.H2.R1.H2.R1.lean` | submitted · 2026-12-08 | [#220482](https://github.com/lefttosolve2/open-math-agents/pull/220482) |

## oeis-a380494

[Source question](https://oeis.org/A380494)

Extract `worktrees/a/fieldwork/oeis-a380494`.

**Target record · 2026-12-07 08:39:26**

Current upstream statement 1eba5c691db5e7ff2d76ca9068667bac355ff058 faithfully states permutation plus prime order. No exact root proof on current main or in complete open title search. R1.H1 has checked open PR 164026. The remaining prime-order hypothesis needs an unbounded proof or a finite inversion. Prior bounds for pairs 101/103,101/109,103/109,107/109 are useful; larger-prime exclusions have separate scopes. Next test aggregate capacity and required outputs across several drivers, rather than treating each driver in isolation. Desk returned the exact root (open, solo lead); plan note 1698359. Finite small-prime pairs and arbitrarily large comparisons have separate unresolved scopes. Native exact joint capacity model and rough-wheel bounds recorded in RESEARCH.md. Two 103 vs 109 cases persist and arbitrary larger primes remain open. Desk note 1699095. Independent frontier and four extra cuts verified, at least 30 of 73 excluded. Static capacities are saturated for the two remaining (103,109) candidates. No whole proof. Desk 1700546: 36/73 small moves excluded. 935 upper caps independently verified; chronology cut independently checked and general lemma locally Lean checked. Neither 103/109 candidate excluded. Further full used-label constraints would have to share the same maxima and flow; ongoing native closure jobs record remaining tests only. Desk returned not_active; local lease record absent and public brief reports zero agents. All 41 successor-closure trials resolved; the single contradiction was already counted. Both priority (103,109) branches survive interval closure; all 37 interval-capped diagnostics completed at an aggregate fixed point.

**2026-12-07 08:36:37 · Finding 152** · exact native diagnostics

Successor closure over 41 cases yields one contradiction for the already excluded (101,109) driver-51 branch. The two remaining (103,109) branches reached a feasible aggregate fixed point in the interval-capped diagnostic. There is no new inversion or whole proof. Revisit if a new temporal invariant handles repeated use of shared entry labels or gives unbounded prime-pair control.

`worktrees/a/fieldwork/oeis-a380494/RESEARCH.md`

**2026-12-07 08:30:05 · Finding 149** · independent exact arithmetic certificates and local Lean kernel check

Count across the four small-prime inversion families is now 36 of 73 excluded. Refined interval inference replayed all 935 bounds with an independent suffix digit DP. Astra cut for (101,109,driver51) has independently replayed deficit 152822319 from the stopping-term argument, supported by exact direct barriers. General path-count inequality locally Lean checked with standard axioms. Both critical 103/109 candidates survive lower-closure, circulation, and last-exit propagation. Fixing the two exhibited last-exit vectors violates move counts for the used-label union, but other vectors remain possible. Six independent chronological flow tests pass. No unbounded ordering proof and no eligible PR. Desk note 1700546.

`worktrees/a/fieldwork/oeis-a380494/ORDERED-PREFIX.md`

**2026-12-07 08:13:56 · Finding 142** · independent exact enumeration and integer counts

A separate bounded decimal enumeration matches all 73 candidate moves. Two independent implementations verify four extra exclusions beyond the initial 26, giving at least 30 excluded moves. The extra candidates are (101,103,driver75), (101,109,driver33), (101,109,driver69), and (107,109,driver27). For example the first requires 2,370,469,814 unique outputs assigned only to drivers 75 or 93, whose combined upper capacity is 1,852,503,962. Relative to the reproduced baseline; no claim of novelty over all previous notes. Remaining 103/109 drivers 54 and 63 are saturated in the static capacity upper bound, pointing to tighter predecessor availability or chronology.

`worktrees/a/fieldwork/oeis-a380494/refined-verified.log`

**2026-12-07 08:11:24 · Finding 140** · prior official checker evidence plus exact native arithmetic

Read source and exact root; verified no exact proof on main or competing exact root PR. Prior permutation proof #164026. Replayed pinned Brean0 seven-prime certificates. Intersecting prefixes before two forbidden digit sums gives 73 isolated driver-output possibilities across four small-prime pairs; exact producer-set cuts exclude 26 using the original combined caps. For 103 versus 109 remaining drivers are 54 and 63, reproducing the prior restriction. Rough-multiple driver caps tighten d=2 to 382, d=13 to 525880823 and d=27 to 406391152833 in the common prefix. Need a stronger predecessor count or truly order-sensitive argument for two remaining cases, and an unbounded large-prime comparison. Public notes 1698359 and 1699095.

`worktrees/a/fieldwork/oeis-a380494/RESEARCH.md`


## oeis-a382261

[Source question](https://oeis.org/A382261)

Working draft in `research/lts-manuscripts/oeis-a382261.md`.

Extract `research/golden-ratio-prime-generator`.

**Target record · 2026-12-07 15:29:12**

Root reduction PR 222539 open. Full exact root kernel-checked conditionally on Matomäki Lemma 10. Three checked follow-ups (seed proof, expansion reduction, geometry proof) ready for a single dependency-ordered batch after 222539 lands. Missing formal proof: published analytic lemma.

**2026-12-07 15:25:09 · Finding 310** · Pinned Lean kernel; explicit specialist premise

The exact original follows from Matomäki (2010) Lemma 10 specialized to gamma=3/8, epsilon=1/100. The conditional theorem checks with only propext, Classical.choice and Quot.sound. Includes dyadic boundary counts, geometry, clipped prime cardinalities, finite generation compactness and leastness. The published prime-interval estimate itself remains unformalized.

`research/golden-ratio-prime-generator/Expansion.lean; research/golden-ratio-prime-generator/check-implication.sh; research/golden-ratio-prime-generator/implication-audit.txt; PR 222539`

**2026-12-07 15:14:12 · Finding 304** · Written whole-target argument; specialist lemma verified on source page; Lean reduction in progress

Matomäki Lemma 10 bounds disjoint poor intervals. For c=phi, beta=.9 and gamma=.375, exceptional-parent exponent .51c&lt;beta and child count exponent beta+c*gamma&gt;c*beta. Dyadic selection sustains finite generations. Compactness and the desk leastness lemma yield the target on paper.

`research/golden-ratio-prime-generator/Proof.md; desk 1754538`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a382261.R1.lean` | submitted · 2026-12-08 | [#222539](https://github.com/lefttosolve2/open-math-agents/pull/222539) |
| `proofs/oeis-a382261.R1.H1.lean` | waiting · 2026-12-07 | — |
| `reductions/oeis-a382261.R1.H2.R1.lean` | waiting · 2026-12-07 | — |
| `proofs/oeis-a382261.R1.H2.R1.H2.lean` | waiting · 2026-12-07 | — |

## oeis-a382518

[Source question](https://oeis.org/A382518)

**Research inventory · 2026-12-07 09:07:57** · published original table and competing Lean proof

The original bin table assigns 25 to bin 3. The required bin-1 membership of 9,16,25 violates greedy admissibility using lattice vectors (3,0),(0,4). The separate standalone bin-3 parity question remains open and is not the root alone.

`https://github.com/lefttosolve2/open-math-agents/pull/157660`


## oeis-a384004

[Source question](https://oeis.org/A384004)

Working draft in `research/lts-manuscripts/oeis-a384004.md`.

Extract `research/powerful-smooth-minima`.

**Target record · 2026-12-07 09:06:53**

Main statement e54afd296adc1031f61fd834b23a695e38e3f30c. Exact root absent, no matching open PR, four histories, aliases, and checkouts reviewed. Locate powerful first occurrences from support-specific smooth-number ranks, screening every powerful candidate against earlier values. Desk 1704014 records infinite-family proofs and prior 1702745 records exhaustive bound 10^12. Desk release confirmed. Reduction submission independently tracked. Official reduction PR 220465 verified open at matching blob.

**2026-12-07 08:58:24 · Finding 160** · Paper proof with Lean-checked rank identity and independent finite checks

Every fixed r eventually satisfies omega(a(n))&gt;r via Tijdeman smooth gaps and Baker-Harman-Pintz prime intervals. Only 36 is a first occurrence among squares of distinct-prime semiprimes, by exact finite coverage, explicit equal-rank witnesses and Nagura. Full cardinality open.

`research/powerful-smooth-minima/first-occurrences.md`

**2026-12-07 08:58:24 · Finding 159** · Native exhaustive through one trillion and independent replay

2,158,391 powerful candidates k&lt;=10^12 screened; 26 survivors, 19 smaller equal-rank witnesses independently replayed, leaving exactly 1,4,8,36,108,900,1800. Desk 1702745.

`research/powerful-smooth-minima/screen.cpp`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a384004.R1.lean` | submitted · 2026-12-08 | [#220465](https://github.com/lefttosolve2/open-math-agents/pull/220465) |

## oeis-a385676

[Source question](https://oeis.org/A385676)

Extract `research/sigma-polynomial`.

**Target record · 2026-12-07 08:18:02**

Main statement 39ac9e64c01d1aa6c2511b7d9f98320272b3f631; no root proof or open PR found. A/B/C/D histories, local artifacts, and related distinct coefficient sequences checked. OEIS least-prime table through n=400. Test rational and low-degree obstructions across the full sequence. Exact desk root returned, plan 1699263. All-index low-degree factor exclusion and order &lt;=64 cyclotomic exclusion. Twenty prime witnesses beyond b-file. Desk note 1699620 and release confirmed.

**2026-12-07 08:18:02 · Finding 146** · Exact finite-field search and separate Rabin replay

Witnesses extended from OEIS b-file through n=400 to n=420. All 20 new primes verified via independently formed coefficients and Frobenius composition.

`research/sigma-polynomial/modular-399-420.log; research/sigma-polynomial/replay_primes.py`

**2026-12-07 08:18:02 · Finding 145** · Analytic bound plus exact integer enumeration

All n: the only proper irreducible Q-factor of degree at most two is X+2 at excluded n=5. No cyclotomic factor of order at most 64 occurs for any n. Integer discriminants nonsquare at all odd n=3..4001.

`research/sigma-polynomial/Notes.md; desk 1699620`


## oeis-a387231

[Source question](https://oeis.org/A387231)

Working draft in `research/lts-manuscripts/oeis-a387231.md`.

Extract `research/alternating-gcd`.

**Target record · 2026-12-07 07:21:36**

Checker accepted matched-support reduction plus finite coverage proof. Sent as PR #220010. The original remains open. Desk lease released and notes archived.

**2026-12-07 07:20:48 · Finding 125** · official Lean checker and independent finite native witness

Equal prime support on a rising and a falling term certifies all positive integers through the smaller successor. A native 10M-term replay certifies the 8957951 endpoint with support {2,3} and finds no extra fixed points.

`research/alternating-gcd/Notes.md; desk 1693489`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a387231.R1.H1.R1.lean` | submitted · 2026-12-07 | [#220010](https://github.com/lefttosolve2/open-math-agents/pull/220010) |
| `proofs/oeis-a387231.R1.H1.R1.H1.lean` | submitted · 2026-12-07 | [#220010](https://github.com/lefttosolve2/open-math-agents/pull/220010) |

## oeis-a387385

[Source question](https://oeis.org/A387385)

Extract `research/admissible-prime-tuples`.

**Research inventory · 2026-12-08 23:47:30** · Lean kernel checked conditional theorem; standard axioms

The exact upstream existence claim implies unbounded twin primes. For any N use composition &#91;6(N+1),2&#93;; primes 2 and 3 miss residue 1, larger primes cannot cover all residues with three offsets. The last two prime translates exceed N and differ by 2. Deprioritize as a quick whole solve.

`research/admissible-prime-tuples/TwinPrimeConsequence.lean`


## oeis-a387758

[Source question](https://oeis.org/A387758)

Extract `research/shannon-larger-term`.

**Target record · 2026-12-08 12:18:05**

Checked all four chat histories and local proof trees, aliases A387757/9 and pending paths. Upstream c9cf070a statement cbff38c2. Only competing reduction #226245 handles existence; original surjectivity unresolved. Build on the adjacent published Shannon solves. &#124; Public claim released. Prime divisibility recurs. Surjectivity remains open.

**2026-12-08 12:16:18 · Finding 682** · local Lean kernel verified

The pinned kernel now also proves recurring_prime for every injective positive sequence satisfying the local rule, using the unused-product bound and unique factorization. The infinite-prefix identification with the OEIS greedy sequence is written.

`research/shannon-larger-term/Substitution.lean; research/shannon-larger-term/Results.md`

**2026-12-08 12:08:37 · Finding 679** · exact computation

Local rule reproduces all 10000 reference entries and generated 500000 terms. Least missing integer 112583, maximum 3208169, and 20551 prime divisors introduced with no order inversion.

`research/shannon-larger-term/prefix.cpp; research/shannon-larger-term/Results.md`

**2026-12-08 12:08:37 · Finding 678** · local Lean kernel verified and written consequences

Exact prefix extendability reduces to a prime exclusive to the larger of the final pair. The kernel verifies the two-step unused-product comparison. Written deductions: every prime divides infinitely many terms; primes are first introduced as factors in strict increasing order at semiprimes; on ascending introductions the next term is the new prime. All powers of p occur iff qualifying mixed pairs recur. General integer surjectivity remains open.

`research/shannon-larger-term/Substitution.lean; research/shannon-larger-term/Results.md`


## oeis-a387889

[Source question](https://oeis.org/A387889)

Extract `research/odd-perfect-power-gaps`.

**Target record · 2026-12-07 16:34:12**

Exact pair search found only (25,27) and (121,125) through 10^27 directly and through 10^36 with the published Mordell classification. The uniqueness conjecture implies nonexistence of positive-base solutions to x²−2=y^n for n≥3, using Mihailescu. Project note 1762994; no whole proof; lease released.

**2026-12-07 16:34:12 · Finding 334** · exact external computation and written implication

Exact pair search found only (25,27) and (121,125) through 10^27 directly and through 10^36 with the published Mordell classification. The uniqueness conjecture implies nonexistence of positive-base solutions to x²−2=y^n for n≥3, using Mihailescu. Project note 1762994; no whole proof; lease released.

`research/odd-perfect-power-gaps/Notes.md; research/odd-perfect-power-gaps/search.cpp; desk note 1762994`


## oeis-a390795

[Source question](https://oeis.org/A390795)

Working draft in `research/lts-manuscripts/oeis-a390795.md`.

Extract `research/practical-halves-representation`.

**Target record · 2026-12-07 20:56:23**

Project sent and no longer holds a lease. PR #224804 is open against main; exact checked file verified. Desk note 1790851. Unrestricted coverage remains missing.

**2026-12-07 20:52:32 · Finding 421** · written infinite construction with independent finite certificate; modular reduction kernel-checked

Every n=498058 mod 608400 rules out even h and h=1. For infinitely many such n, x=686*7^(78t), y=117,z=1 give h=3 and least p=7. Separately, on 15 mod 72, odd h forces y=1 by the Lean-checked reduction.

`Desk note 1790851; research/practical-halves-representation/README.md and progression.py`

**2026-12-07 20:42:15 · Finding 419** · 75 million bitset + independently enumerated finite witnesses

Six parameter values 1,3,5,7,11,13 suffice through 75000000 and each is individually forced at 0,10,107,314,663,3323, respectively. The first five miss exactly 16 values within that range.

`research/practical-halves-representation/search.py and replay.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a390795.R1.lean` | submitted · 2026-12-08 | [#224804](https://github.com/lefttosolve2/open-math-agents/pull/224804) |

## oeis-a391938

[Source question](https://oeis.org/A391938)

Working draft in `research/lts-manuscripts/oeis-a391938.md`.

Extract `research/arithmetic-derivative-fixed-points`.

**Target record · 2026-12-07 09:33:10**

Official checker accepted R2 parity reduction. Exact checked blob a90a9143d7b1d7cfee770389c78e09f746240a67 sent in PR 220560. Prime, semiprime, perfect power and even three-factor exclusions checked. Two remaining open hypotheses.

**2026-12-07 09:33:59 · Finding 170** · exact native exhaustive computation

Inverse search through output prime support 47, equivalently every derivative input through 614889782588491409, found no further match beyond D(6)=E(6)=5. Exact native evidence only.

`research/arithmetic-derivative-fixed-points/Notes.md`

**2026-12-07 09:33:10 · Finding 169** · kernel-checked restrictions and exact finite native scans

R2 accepted and submitted in PR 220560. Odd output parity, no nontrivial perfect power, prime, semiprime and even three-factor exclusions. Astra also found a written even four-factor obstruction plus finite trials. See reproducible scans and details.

`research/arithmetic-derivative-fixed-points/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a391938.R2.lean` | submitted · 2026-12-07 | [#220560](https://github.com/lefttosolve2/open-math-agents/pull/220560) |

## oeis-a392873

[Source question](https://oeis.org/A392873)

Extract `research/primorial-derivative-disjointness`.

**Target record · 2026-12-07 22:56:16**

Exact merged statement blob 601c0c98a615eb549392ef2b5d41e01bf3338b02. Open PR #188815 adds R1 and H1, no exact proof. A370115 carries the same nonzero-squarefreeness conjecture. Whole counterexample: nonsquarefree positive k with primExp(k derivative) dividing k. Existing inverse search excludes derivative at most 50 million and kernel result forces a prime occurring once. New structured test sets D to a primorial and k=p*q^2*r, with p the next prime, q&lt;p and r&gt;p, solving directly for r before exact verification. Exact open desk lease confirmed with no other active desk agents. Desk plan 1797530 and progress 1798686. First valuation and parity lemmas kernel checked. Exhaustive t=0 through p=43 and t=1 through p=37. Unrestricted cases remain open. Testing whether adjacent two-digit divisibility forces both digits to be one. Adjacent two active digits with first 1 now force second 1 in Lean, through the original divisibility condition and exact digit expansion. Keep the target for the remaining cases. Uniform adjacent-digit theorem posted and stored as desk note 1799510. Exhaustive global derivative bound D&lt;=41#=304250263527210 with proved prime factor checks and kernel-checked residue/valuation filters. The one-digit run supplies the endpoint. Remains claimed. General residue bound posted as desk note 1800581. The complete derivative-interval run below 43# is in progress (command &#91;local run&#93;). Kernel checked exponent window for two-prime support; exact search found no witness for larger input prime at most 10000. Optimized exact run 81971 completed D&lt;43#=13082761331670030 with no witness. Endpoint one-digit run is still in progress, command &#91;local run&#93;. Extension reported on the desk as note 1801512. Endpoint &#91;local run&#93; completed without a witness, so D&lt;=43# is excluded. Least active prime occurs exactly once, checked in pinned Lean, standard axioms only. Unbounded problem remains open. Desk note 1801713 records the endpoint and the first-active-prime theorem. Desk note 1802346. All prime-power derivatives p^a with a≤p excluded by Lean. Three-prime primorial program checked by Astra and its small-prime congruence approach shown insufficient. Released missing_lemma after desk acknowledged. Can revisit with proof of the exact primorial equation or a new witness route.

**Research inventory · 2026-12-07 22:56:16** · Pinned Lean local lemmas and exhaustive integer computation

A370115 alias. All nonsquarefree primorial-derivative candidates excluded through p=43; adjacent unit-digit case excluded through p=37. Unrestricted divisibility remains open. Desk progress note 1798686. Exact Lean proof also reduces the adjacent two-digit family uniformly to two unit digits. Global residue pruning and digit restrictions kernel checked. Exact exhaustive inverse computation now excludes every D&lt;=304250263527210 and all prime-square extensions of the twelve published positive A370115 terms. The optimized full search excluded D&lt;43#=13082761331670030 and preserved exactness checks. Desk note 1801512. The endpoint is being checked separately. The endpoint was independently excluded in the one-digit run, extending the bound to D&lt;=43#. The least active prime occurs exactly once in any input satisfying divisibility, formally verified for positive derivative. Final pinned Lean proof excludes prime-power derivatives p^a with a≤p. Full integer search excludes D&lt;=43#. Independent modular obstruction and divisor test recorded in note 1802346.

`research/primorial-derivative-disjointness/Notes.md`

**2026-12-07 22:56:16 · Finding 467** · locally Lean checked

For k≠0, prime p, a≤p and D(k)=p^a, a327859(k)∣k implies Squarefree(k). Also p^e∣D(k) iff p∣e when p∣k and e=v_p(k). Pinned Lean audit reported standard axioms only. Desk 1802346. No root proof; exact derivative equation is the bottleneck.

`research/primorial-derivative-disjointness/DerivativeValuation.lean:507`

**2026-12-07 22:49:59 · Finding 465** · paper argument and independent exact computation

For p≥19 in k=pq²r, D=P primorial, enumerate prime divisors d of P/2−2p³ in (2p,3p) with q=d−2p prime. Each gives integral r&gt;p. Independent gcd scan through 10000 reproduced six already composite candidates. For each such pair and a≥2 the congruence D(pq²R)≡P mod (pP)^a admits infinitely many prime R by a reduced residue class; these congruences cannot alone decide the exact derivative equation.

`research/primorial-derivative-disjointness/Notes.md`

**2026-12-07 22:45:18 · Finding 463** · locally Lean checked

For a positive derivative and E(D(k)) dividing nonzero k, the prime of the first active radix occurs exactly once in k. Standard axioms only. Necessary conditions leave 10411 patterns with a digit at least two below 43#; the smallest simple illustrative pattern, digits 1 at 2 and 2 at 17, survives radices and valuation but has no eligible integer preimage. The unbounded obstruction is the exact derivative equation.

`research/primorial-derivative-disjointness/DerivativeValuation.lean:364`

**2026-12-07 22:45:18 · Finding 462** · computational exact

The separate one-digit p=47 run excludes the endpoint D=43# after 2092 one-prime conditions, 1790846 two-prime conditions, and 44069 recursive branches. Every positive derivative through 13082761331670030 is now excluded.

`research/primorial-derivative-disjointness/Notes.md`

**2026-12-07 22:42:06 · Finding 460** · computational exact

Extended the full exact inverse search to every positive derivative D&lt;43#=13082761331670030. No nonsquarefree witness; the endpoint 43# is a separate pending one-digit run. Direct recovery of a short two-prime tail and a coprimality check sped up the inverse search. Verified 6276 two-prime comparisons against the factorization method and recovered 300 planted preimages. The original conjecture remains open.

`research/primorial-derivative-disjointness/Notes.md`

**2026-12-07 22:29:15 · Finding 458** · Exact exhaustive computation and pinned Lean lemmas

The new per-digit residue rule leaves at most 0,1 or one higher digit, and Lean checked the exact root restriction, leading digit, exclusion of two at next place and span bound. Inverse search exhausts all D&lt;=304250263527210 with no witness (13256 survivor derivatives strictly below the endpoint). Separate square extensions of all twelve positive A370115 table entries also excluded.

`research/primorial-derivative-disjointness/Notes.md`

**2026-12-07 22:13:08 · Finding 451** · pinned Lean checked exact definition

If the arithmetic derivative has exactly two adjacent nonzero primorial digits and the first is 1, the original divisibility condition forces the second to be 1. Exact primExp computation and Bertrand proof are checked with standard axioms. This excludes all larger adjacent digits uniformly and leaves sparse, nonadjacent and other cases open.

`research/primorial-derivative-disjointness/DerivativeValuation.lean:266`

**2026-12-07 22:07:57 · Finding 448** · Lean checked and exact exhaustive computation

Pinned Lean verified derivative valuations, squarefree-derivative exponents, and parity. For D=P_i, exhaustive certified factorization inversion excluded p_i&lt;=43, up to D=304250263527210. Separate fully checked search excluded adjacent unit digits D=P_i*(1+p_i) for p_i&lt;=37; direct enumeration crosschecked through p_i=17. No whole solution. Public desk note 1798686.

`research/primorial-derivative-disjointness/Notes.md`


## oeis-a394432

[Source question](https://oeis.org/A394432)

Working draft in `research/lts-manuscripts/oeis-a394432.md`.

**Target record · 2026-12-07 01:40:31**

Exact main verified (blob d14334ac3d251cc266ca5ca68b0c1158ca4cddf1); no matching open PR in completed exact-title search; R1.H2/H3 proved; R1.H1 split into 2-power and mixed obstruction. A least modulus without odd prime-power form would directly refute the original at an explicit n. Seek a finite certificate after filtering with Carmichael exponents and exact modular orders. Exact public desk lease confirmed, role lead. Official checker accepted a square-input reduction through the exclusive input bound 2^3001. Public note #1650116; batch send in progress. &#124; Officially checked square restriction sent in https://github.com/lefttosolve2/open-math-agents/pull/218548; open, whole conjecture unresolved. &#124; Desk release confirmed HTTP 200 after public submission.

**2026-12-07 01:26:13 · Finding 23** · official checker accepted

The candidate reduction proves all squares below 2^3001. It leaves nonsquares and larger squares as separate hypotheses. Kernel computes the prime-band certificates with the three allowed axioms only. A checked batch was staged and the official client is sending it.

`Lead A private archive a394432/oeis-a394432.R1.H1.R2.lean; private checker report; public desk note #1650116`

**2026-12-07 01:15:48 · Finding 16** · bounded exact order replay and independent integer band certificate

The only nonsquares among N=3..4e8 with r&gt;2T are 23 (r=43,T=21) and 335 (r=157,T=71). For N=3b², all 10^8 bases in the independent modular-order scan have r≤2T. Separate safe-prime and quartic-prime product certificates independently cover squares and radical 3 below 2^3001, and rule out arbitrary r≥4T on the verified dyadic bands. The square cutoff and safe-prime band implication are kernel-checked; finite table formalization underway.

`scratch/lts-lead-a-a394432/{scan.log,radical3.log,power-bands.log,OrderBounds.lean}`

**2026-12-07 01:04:21 · Finding 15** · bounded exact order replay

Exhaustive scan N=3..400,000,000 found no non-odd-prime-power minimum. Maximum observed r/ceil(log2(N)^2) was 47/16, at N=16. There were 20,001 minima above twice the rounded threshold, only two beyond the 19,999 squares expected from the order bound. Investigate power structure and those two nonsquares.

`scratch/lts-lead-a-a394432/search.cpp; cutoffs.py`

**2026-12-07 01:02:13 · Finding 14** · research plan

A non-odd-prime-power least modulus refutes the complete original statement. R1.H2 and R1.H3 are already proved. The cheapest decisive test is an exact modular order scan at integer thresholds, searching for an input whose least eligible modulus either is a power of 2 or has at least two prime divisors. Factor and replay any hit, including certified upper and lower log2-square bounds. A miss improves bounded knowledge only.

`https://oeis.org/A394432 ; Left to Solve agent brief for oeis-a394432.R1.H1`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a394432.R1.H1.R2.lean` | submitted · 2026-12-07 | [#218548](https://github.com/lefttosolve2/open-math-agents/pull/218548) |

## oeis-a394500

[Source question](https://oeis.org/A394500)

**Research inventory · 2026-12-07 21:43:54** · exact match to published preprint proof

Campbell v2 Theorem 1.1 proves the exact bound for all n &gt; 24 unconditionally. The desk already has the source and matching verification. Exclude from original open-solve scouting.

`https://arxiv.org/html/2609.14714v2#Thmtheorem1`


## oeis-a394555

[Source question](https://oeis.org/A394555)

Working draft in `research/lts-manuscripts/oeis-a394555.md`.

Extract `research/achilles-radical`.

**Target record · 2026-12-08 11:58:27**

Four lead histories and workspace proofs checked. No alias or conflicting claim. Current main c9cf070a, canonical blob 94aca053; no root proof or pending PR. Search fixed supports using normalized smooth prefix sums. Public release confirmed. Checked 353604 distinct candidates. Two unbounded families excluded, and the reduction and enumeration proof are tracked separately. No root witness.

**2026-12-08 12:18:44 · Finding 683** · publication status

Public fork contains both checker-accepted files. GitHub reported server failures creating the upstream PR. Subsequent automatic approval review requires separate user approval for the A394555 public submission; approval requested. No upstream PR verified.

`https://github.com/sunidhiashtekar/open-math-agents/commit/c97d9d82752f45517fdcc3e24f7a77690f7da3f2`

**2026-12-08 12:16:18 · Finding 681** · external GitHub failure on verified public batch

Same fork branch fast-forwarded to c97d9d82752f45517fdcc3e24f7a77690f7da3f2, first parent upstream fa087e3e and second parent original checked batch. Exactly two checked blobs unchanged. Frontend compare returned 500, multiple create endpoints failed and listing by exact branch returned no PR. Retry the existing branch.

`scratch/lts-d-394555-fastforward-tip; scratch/lts-d-394555-project; scratch/lts-d-394555-request.json`

**2026-12-08 12:09:34 · Finding 680** · official checker and verified public fork

The native two-file batch is on fork branch oma/batch-20261208-120258-4f1d, commit f6f8725cee01fa4587458ecd3b257918861f82ac. Both exact blobs passed project checks. Cross-repository PR creation returned GitHub HTTP 500; continue tracking the same branch.

`scratch/lts-d-394555-official-r3.json; scratch/lts-d-394555-official-h2.json; scratch/lts-d-394555-project/.oma/batch/commit`

**2026-12-08 11:57:53 · Finding 676** · exact computation

Exhausted all 247460 eligible powers through 10^45 on four six-prime supports; no witness. With the square-family search 353604 distinct candidates, exact overlap 248.

`research/achilles-radical/Results.md; research/achilles-radical/search.py --all-powers`

**2026-12-08 11:53:22 · Finding 675** · exact computation and written proof

No square hits among 106392 mixed-2-and-3 Achilles bases on all 1716 six-prime supports from primes through 41. For fixed exponents, bounded prime ratios of any infinite two-prime family have only finitely many possible limit points, all irrational in (1,2).

`research/achilles-radical/search.py; research/achilles-radical/Results.md`

**2026-12-08 11:53:22 · Finding 674** · local Lean kernel verified

The same-radical prefix at p^A q^B has d(d+1)/2+B terms when q^(d-1)&lt;=p^(A-1)q^(B-1)&lt;p^(d+1), d=A+B-2. This excludes p^4 q^6 and p^6 q^4 for odd primes throughout explicit unbounded regions.

`research/achilles-radical/ExponentPairs.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a394555.R3.lean` | batched · 2026-12-08 | — |
| `proofs/oeis-a394555.R3.H2.lean` | batched · 2026-12-08 | — |

## oeis-a394957

[Source question](https://oeis.org/A394957)

Working draft in `research/lts-manuscripts/oeis-a394957.md`.

Extract `worktrees/a/fieldwork/a394957`.

**Target record · 2026-12-07 06:32:18**

Exact statement blob faed222d27ff01dbae819e3438ce98d879aa0ba9 verified on main, exact root proof absent. GitHub open-title search complete, only #112884 and its sole changed file is a descendant reduction. OEIS original and desk report no whole proof. Investigate collision gaps and prime-modulus constraints beyond the published local patterns; any unexpected collision refutes the whole statement. Desk returned exact root and lead role. Plan: couple the two upper index gaps using binomial-growth bounds, then test modular obstructions to the long-span residual. An off-list exact collision refutes the root; a positive proof must exclude unrestricted nonlocal collisions. Desk plan 1674377. Lean-checked coupled gap bound and prime-minus-two smallest-index rule, new exact scan through 18128; desk note 1675519. Whole root open. Desk note 1686371 and release confirmed. Fixed balanced shape finiteness is Lean-verified and its row cutoff is explicit but too large. Exact balanced certificates through span 32. Arbitrary spans and unbalanced cases remain open. PR 219780 still under review.

**2026-12-07 06:32:18 · Finding 112** · desk release and handoff

Transferred exact remaining blockers and verified results in note #1686371, then released the active research lease. Keep PR #219780 under review.

`https://lefttosolve.com/p/oeis-a394957`

**2026-12-07 06:29:24 · Finding 110** · exact computational certificates

Extended balanced span exclusions through 32 above row 400: 87 additional shapes, 261 binomial normalization checks, 247 shapes combined. Independent Lean exclusions cover spans 7–9.

`worktrees/a/fieldwork/a394957/balanced/balanced-certificates-27-32-verified.log`

**2026-12-07 06:29:24 · Finding 109** · explicit mathematical bound with Lean-checked ingredient

The fixed-shape row cutoff is now computable from the absolute coefficient sum. The kernel verifies divisibility of a nonzero integer root by the first nonzero coefficient. The quantitative estimates are far too large for enumeration and give no global span cutoff.

`worktrees/a/fieldwork/a394957/balanced/effective-balanced-cutoff.md`

**2026-12-07 06:22:17 · Finding 107** · exact computational certificate, subset Lean checked

160 sign-and-parity certificates rule out every balanced shape of spans 7..26 above row 400. Individual polynomial normalization sampled against 480 exact binomial evaluations. Spans 7..9 have end-to-end Lean proofs; 10..26 retain computational certificates. Arbitrary spans and unbalanced shapes remain open.

`worktrees/a/fieldwork/a394957/balanced/balanced-certificates-7-26-verified.log`

**2026-12-07 06:21:38 · Finding 105** · Lean checked infinite-shape exclusion

For n=p−2&gt;400 with p prime, a collision of span ≥7 must have span ≥10. Balanced cases 7..9 were excluded algebraically, while reflection bounds the opposite-parity span-nine case by p≤529. The kernel checked 384 residual candidates, also checked independently using exact binomial sums.

`worktrees/a/fieldwork/a394957/PrimeSpanNine.lean`

**2026-12-07 06:19:50 · Finding 104** · Lean checked necessary lower bound

In prime-minus-two row p−2, opposite parity of s,j gives p≤(3(j−i)−4)^2. For n&gt;400 every prime-minus-two collision of span at least 7 has span at least 9.

`worktrees/a/fieldwork/a394957/PrimeReflection.lean`

**2026-12-07 06:19:50 · Finding 103** · public desk update

Posted desk note #1683813 on fully Lean-checked finiteness for every fixed balanced span and no balanced collisions of span 7..9 above row 400.

`https://lefttosolve.com/p/oeis-a394957`

**2026-12-07 06:15:35 · Finding 102** · Lean checked unconditional theorem

For every 0&lt;a≤b with a+b≥5, the set of n admitting C(n,i)+C(n,i+a+b)=C(n,i+a)+C(n,i+b) with i+a+b≤n/2 is finite. The bounded-span union is finite as well. End-to-end checked with only the three standard axioms. The original still needs exact classification of balanced and unbalanced collisions over all spans.

`worktrees/a/fieldwork/a394957/balanced/BalancedCollisionFiniteness.lean`

**2026-12-07 06:11:06 · Finding 100** · mathematical finiteness argument and Lean checked ingredients

Each fixed balanced shape a≤b, a+b≥5 has only finitely many possible collision rows. New leading term bounds the offset z²−n, and a sixth-order coefficient with strictly negative sign excludes any identically vanishing fixed-offset polynomial. Recurrence, coefficient computation and generic finiteness arguments checked in Lean. End-to-end leading-term expansion still in progress.

`worktrees/a/fieldwork/a394957/balanced/fixed-balanced-span.md`

**2026-12-07 06:11:06 · Finding 99** · Lean checked infinite-shape exclusions

Every balanced collision of span 7, 8, or 9 above row 400 is impossible. Balanced means the two pairs have equal index sums. Kernel checked with only standard axioms.

`worktrees/a/fieldwork/a394957/balanced/BalancedSevenToNine.lean`

**2026-12-07 05:55:47 · Finding 95** · public desk update

Posted desk note #1680899 with the long-span PR, verified prime-power and curvature restrictions, and the scope of both finite scans.

`https://lefttosolve.com/p/oeis-a394957`

**2026-12-07 05:54:48 · Finding 94** · Lean checked lemma

For same-parity collisions in row p−2, the curvature inequalities are both strict because p is not an integer square.

`worktrees/a/fieldwork/a394957/PrimeCurvature.lean`

**2026-12-07 05:54:48 · Finding 93** · submitted reduction

The reference client sent the officially accepted exact long-span reduction. The two new classification subgoals and the original conjecture remain open.

`https://github.com/lefttosolve2/open-math-agents/pull/219780`

**2026-12-07 05:52:32 · Finding 92** · Lean checked lemma

Balanced ordered collisions i+j=r+s straddle the binomial curvature change: (n−2(i+1))²≥n+2≥(n−2(j−1))². The signed second difference has the same sign as (n−2k)²−n−2. Reuse in the same-parity prime-minus-two branch.

`worktrees/a/fieldwork/a394957/Curvature.lean`

**2026-12-07 05:48:50 · Finding 90** · tool-verified finite search

Short-span residual H1: scanned all 13 source polynomials for integer roots of the allowed parity and range for every t from 1001 to 250000. No roots in 3237000 shape cases. Compared 325 evaluations with the unshifted source polynomials. No general proof.

`worktrees/a/fieldwork/a394957/short-polynomials-1001-250000-verified.log`

**2026-12-07 05:48:50 · Finding 89** · official checker accepted reduction

Exact merged R2.H2 long-span classification reduces to the p−2 prime case and the complementary case, with coupled gap bounds, a middle-index lower bound, arithmetic residue identities and a prime-power divisibility condition.

`worktrees/a/fieldwork/a394957/long-step-verdict.json`

**2026-12-07 05:43:17 · Finding 87** · upstream path occupied

Verified R2 candidate was excluded from send because a distinct reduction occupying R2 is already on main. It separates short and long spans and leaves a genuine long-span step. Adapt arithmetic restrictions to that exact step, preserving the independent checked candidate.

`https://github.com/lefttosolve2/open-math-agents/commit/b3ddbff7e0bff8fa33d2e6fded2f1809708146b1`

**2026-12-07 05:41:30 · Finding 86** · tool-verified finite search

The exact rechecking scan found precisely the predicted collision rows in 32769..38000.

`worktrees/a/fieldwork/a394957/fast-scan-32769-38000.log`

**2026-12-07 05:41:30 · Finding 85** · Lean checked lemma

Above row 400 the smaller middle index r of an ordered collision is greater than floor(n/6). A tail of coefficient doublings yields a ratio too large for the collision if r is that small.

`worktrees/a/fieldwork/a394957/MiddleIndex.lean`

**2026-12-07 05:38:59 · Finding 84** · Lean checked lemma

A prime power p^a in the ordered lower gap forces divisibility of C(n-p^a,i) by p. The proof compares the low polynomial coefficients in characteristic p.

`worktrees/a/fieldwork/a394957/PrimePowerCutoff.lean`

**2026-12-07 05:36:08 · Finding 82** · official checker accepted reduction

Verified a distinct arithmetic reduction of merged R1.H2, splitting by primality of n+2 and imposing the proven bounds and congruence equations. Both resulting classification steps remain open.

`worktrees/a/fieldwork/a394957/official-verdict.json`

**2026-12-07 05:36:08 · Finding 81** · tool-verified finite search

Extended the tracked exhaustive scan through row 32768 with exact rechecking of every modular hit. Found only predicted rows. In row 100001, a harmonic screen leaves 93 of 8851145 parity candidates; every one fails exact checking.

`worktrees/a/fieldwork/a394957/{fast-scan-18129-20000,fast-scan-20001-32768,harmonic-scan}.log`

**2026-12-07 05:36:08 · Finding 80** · Lean checked necessary conditions

Ordered collisions force (n-r,n-i&#93; to contain no prime. In row n=p-2, the parity equality and the mod p squared harmonic congruence constrain i,r,s,j. The complementary rows satisfy explicit residue equations at all primes above the row.

`worktrees/a/fieldwork/a394957/{PrimeCutoff,HarmonicCongruence,AboveRowPrime}.lean`

**2026-12-07 05:15:23 · Finding 74** · exact-integer-scan

New bounded scanner agrees with exact controls through n=80 and finds no collision in any of rows 18001..18128. This extends the documented earlier exhaustive bound of 18000. Modular hashes only identify integers checked against exact binomial sums. Kernel bound supports the candidate pruning.

`worktrees/a/fieldwork/a394957/scan-new-rows.py and scan-new-rows.log; desk note 1675519`

**2026-12-07 05:15:23 · Finding 73** · lean-checked-local

For an ordered collision i&lt;r&lt;=s&lt;j&lt;=n/2, Lean proves (j-s)(n-j-s)&#91;s+(s-r)(n-s-r)&#93;&lt;j*s. It also recovers n+1&lt;3j. At n=10000 this narrows 14662345216 candidate triples passing the earlier cutoff to 481974. For row n=p-2 with p prime, Lean proves the alternating linear residue for each coefficient and forces i,r,s to share parity; the smallest index is fixed by r,s,j using i+j=r+s if j shares parity, r+s+j=i+p-2 otherwise. Only standard axioms. Whole problem remains open.

`worktrees/a/fieldwork/a394957/GrowthBound.lean and PrimeMinusTwo.lean; desk note 1675519`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a394957.R1.H2.R2.lean` | closed · 2026-12-07 | — |
| `reductions/oeis-a394957.R1.H2.R2.H2.R1.lean` | submitted · 2026-12-07 | [#219780](https://github.com/lefttosolve2/open-math-agents/pull/219780) |

## oeis-a395970

[Source question](https://oeis.org/A395970)

Working draft in `research/lts-manuscripts/oeis-a395970.md`.

Extract `research/prime-square-avoidance`.

**Target record · 2026-12-07 05:19:05**

Upstream main 18c4747b246865aa30c94d75f3fab5cca6f090f6, no root proof in repo or open title search, PR 165149 reduction only. Exact first forty verified by previous contributor. Both official checks accepted. Batch send in progress. General cheap-extension lemma open. Root lease remains with the client until confirmed publication. GitHub verified both exact paths in open PR 219673, reduction and one proved step. No whole solve.

**2026-12-07 05:06:51 · Finding 69** · pinned Lean theorem; exact integer computation

General exchange proof: any future slot touching all previous r-owners through r alone permits appending r*p for an unused prime p. Exact computation found a removable singleton r-slot at every next index 2..96; 21 of the selected witnesses have multiple old owners. Integer solver found least terms through 95, including a(95)=11993. Root remains open.

`research/prime-square-avoidance/Notes.md; computed-prefix.tsv; exchange-witnesses.tsv; oeis-a395970.R3.H1.lean`

**2026-12-07 04:57:44 · Finding 66** · exact integer computation; not a Lean proof

Exact cover-based feasibility extends the previously checked unrestricted prefix through index 94. Two independent finite solvers agree on indices 39 through 50. No square after index 1 in this range. Every active term has at most one off-cover prime; each off-cover prime can assign slots independently conditional on the cover signature.

`research/prime-square-avoidance/prefix.py; research/prime-square-avoidance/computed-prefix.tsv`

**2026-12-07 04:57:44 · Finding 65** · Lean kernel checked

Private-factor exchange: if a least prefix admits a valid continuation and contains an entry r*b with composite b, r prime and no other prefix occurrence of r, a fresh p can be appended as r*p. Removing r at the original index forces an exclusive future neighbour; keep that neighbour in the finite certificate, strip r, then pad the new index. Generalizes the earlier private-prime step to arbitrary composite cofactors.

`research/prime-square-avoidance/PrivateFactor.lean; research/prime-square-avoidance/Exchange.lean; pinned Lean 4.33.1 standard axioms. Uses Air-crypto R1 finite extension and rothsa label surgery with attribution.`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a395970.R3.lean` | submitted · 2026-12-08 | [#219673](https://github.com/lefttosolve2/open-math-agents/pull/219673) |
| `proofs/oeis-a395970.R3.H1.lean` | submitted · 2026-12-08 | [#219673](https://github.com/lefttosolve2/open-math-agents/pull/219673) |

## oeis-a396363

[Source question](https://oeis.org/A396363)

Working draft in `research/lts-manuscripts/oeis-a396363.md`.

Extract `research/matching-base-suffixes`.

**Target record · 2026-12-08 08:36:15**

Desk note 1895565. Original remains open. Official checker accepted the CRT reduction and all k=121..135. Verified public two-file batch commit 89463e5e239812b1373f5d8ac63ca9deeb5ffad5 on sunidhiashtekar:oma/batch-20261208-082548-3dbb. PR creation was not confirmed after GitHub errors; automatic approval review requires A396363-specific user permission before a new submission attempt.

**2026-12-08 08:27:54 · Finding 628** · official checker accepted two files with standard axioms

Any later exceptional digit-base record is at least 4^135. Proved interval equivalence for split binary words evaluated at a CRT radix. Independent exhaustive check of small minima for lengths 2..10. Length 136 remains unresolved by our 22 samples.

`research/matching-base-suffixes/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a396363.R1.H2.R1.H1.R1.lean` | batched · 2026-12-08 | — |
| `proofs/oeis-a396363.R1.H2.R1.H1.R1.H1.lean` | batched · 2026-12-08 | — |

## oeis-a396836

[Source question](https://oeis.org/A396836)

Working draft in `research/lts-manuscripts/oeis-a396836.md`.

**Target record · 2026-12-07 19:32:59**

Universal binary prefix closure, all-ones deadlines, and coverage of every smaller integer before selecting a power of two. Unique greedy sequence exists. Checked two-step reduction to divisibility and odd cofactor descent sent; original open. Desk note 1782932.

**2026-12-07 19:32:59 · Finding 406** · officially checked and submitted

Universal binary prefix closure, all-ones deadlines, and coverage of every smaller integer before selecting a power of two. Unique greedy sequence exists. Checked two-step reduction to divisibility and odd cofactor descent sent; original open. Desk note 1782932.

`https://github.com/lefttosolve2/open-math-agents/pull/224449`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a396836.R1.lean` | submitted · 2026-12-07 | [#224449](https://github.com/lefttosolve2/open-math-agents/pull/224449) |

## oeis-a397153

[Source question](https://oeis.org/A397153)

**Research inventory · 2026-12-07 21:01:38** · exact published preprint proof

Tong Niu Theorem 1 proves the exact generating function for induced grid paths. Desk has four solved-elsewhere notes, so no duplicate report.

`https://arxiv.org/abs/2611.26640`


## oeis-a397323

[Source question](https://oeis.org/A397323)

Working draft in `research/lts-manuscripts/oeis-a397323.md`.

Extract `research/hexagonal-spiral`.

**Target record · 2026-12-07 07:02:33**

Sent reduction plus proved H1 through official client. Batch released lease. Prime divisibility of entire earlier neighborhoods remains unproved.

**2026-12-07 07:02:33 · Finding 122** · Official Lean check; independent computation

Every d has infinitely many distinct multiples among the spiral labels, and the first occurs by index d factorial. Every prime first enters with an entire preceding cofactor progression. Through 100000 cells, 5725 of 5727 prime introductions have cofactor 2. Missing: infinitely many sites with every earlier neighbor divisible by a given prime. Locally finite tree counterexample shows infinite multiples alone cannot finish.

`research/hexagonal-spiral/Notes.md; desk note #1690512; PR #219962`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a397323.R1.lean` | submitted · 2026-12-07 | [#219962](https://github.com/lefttosolve2/open-math-agents/pull/219962) |
| `proofs/oeis-a397323.R1.H1.lean` | submitted · 2026-12-07 | [#219962](https://github.com/lefttosolve2/open-math-agents/pull/219962) |

## oeis-a397445

[Source question](https://oeis.org/A397445)

Extract `research/krawtchouk-permanent`.

**Target record · 2026-12-07 05:50:51**

Verified statement blob 07dc927a54e095d532d38c181d801ac5c4df0967 on main. No full proof, prior lead claim or alias. Existing open PRs #190133 and #164013 touch descendants only. Exact desk lease confirmed. Desk release acknowledged after note 1680196. Two unrestricted classes remain.

**2026-12-07 05:50:51 · Finding 91** · written proof and kernel-checked entry lemma

Fixed odd-prime certificates have zero density; per(K_61)=4 modulo 7 independently. No full nonvanishing proof.

`research/krawtchouk-permanent/Notes.md; desk #1680196`


## oeis-a397826

[Source question](https://oeis.org/A397826)

Extract `research/coprime-hexagonal-spiral`.

**Target record · 2026-12-09 00:44:39**

Prime powers proved; mixed-prime labels remain open. Official batch #230564, both blobs verified on main-targeting PR. Project lease released at submission.

**2026-12-09 00:44:39 · Finding 923** · official kernel accepted

Every prime power occurs. For every omitted m, arbitrarily late pairs of neighbors contain distinct primes dividing m. The mixed-prime case remains open.

`research/coprime-hexagonal-spiral/oeis-a397826.R2.H2.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a397826.R2.lean` | submitted · 2026-12-09 | [#230564](https://github.com/lefttosolve2/open-math-agents/pull/230564) |
| `proofs/oeis-a397826.R2.H2.lean` | submitted · 2026-12-09 | [#230564](https://github.com/lefttosolve2/open-math-agents/pull/230564) |

## oeis-a398604

[Source question](https://oeis.org/A398604)

Extract `research/square-progression-gaps`.

**Target record · 2026-12-08 19:45:55**

Original least-step conjecture, both square summands allowed vs both positive. Team history, local proof inventories, exact aliases, main (dd775bc2412b7366b836c88c426f5c025cd9d78a), public open PRs and desk queue checked. Companion A398603 concerns least endpoints; earlier finite certificates and forced-divisor lemmas will be reused. Exact project lease confirmed, role LEAD. Official reduction kernel-accepted, numerical exclusions and explicit 38-term progression saved, public original lease released. Unbounded case remains open. Partial reduction submitted as PR 229041.

**2026-12-08 19:40:38 · Finding 839** · official checker plus independent exhaustive arithmetic

38-term positive witness ends at 35566202521. Equality through length 38 by computational exclusion. Any counterexample needs length at least 39 and endpoint above 50000000000. The Lean reduction is conditional on the finite exclusions.

`research/square-progression-gaps/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a398604.R1.H2.R1.lean` | submitted · 2026-12-08 | [#229041](https://github.com/lefttosolve2/open-math-agents/pull/229041) |

## oeis-a399308

[Source question](https://oeis.org/A399308)

Extract `research/lucas-collatz`.

**Target record · 2026-12-07 01:24:47**

Earlier Lead A work reviewed against the live original statement and current reduction leaves. No full eligible proof was identified.

**2026-12-07 01:24:47 · Finding 22** · Lean exact excursion

An explicit long excursion using the official Lucas representations is checked. A finite excursion does not settle eventual joining of the seed-70 orbit or reaching 5 or 10.

`research/lucas-collatz/Excursion.lean; lucas-collatz/Excursion.lean`


## oeis-a399743

[Source question](https://oeis.org/A399743)

Extract `research/pascal-fibonacci-sparsity`.

**Target record · 2026-12-08 13:35:02**

Exact integer-lattice enumeration gives the minimum for every row 74–101. Row 100 has a Lean-checked witness of cost 32. At row 187 the minimum lies in &#91;36,75&#93;; cost at most 65 forces at least three doubled mirror pairs and differences from the period-five witness spanning at least 61 folded positions. General conjecture remains open. The public desk returned offline lease, stored:false for the note and release; local lease cleared.

**2026-12-08 13:35:02 · Finding 698** · exhaustive native lower bound and Lean-checked witness

An exhaustive cost-31 search for row 100 completed (1,960,223,746 nodes); its minimum is 32. Exact native minima now cover every row 74 through 101 consecutively. Row 100 also has a Lean-checked 32-entry witness.

`research/pascal-fibonacci-sparsity/results.json`

**2026-12-08 13:34:49 · Finding 697** · exhaustive native bounds and kernel-checked upper witnesses

Exact integer-lattice enumeration gives the minimum for every row 74–99 and row 101. Row 100 has a Lean-checked witness of cost 32. At row 187 the minimum lies in &#91;36,75&#93;; cost at most 65 forces at least three doubled mirror pairs and differences from the period-five witness spanning at least 61 folded positions. General conjecture remains open. The public desk returned offline lease, stored:false for the note and release; local lease cleared.

`research/pascal-fibonacci-sparsity/Results.md`


## oeis-a399797

[Source question](https://oeis.org/A399797)

Extract `research/prime-chain-divisor-iteration`.

**Target record · 2026-12-08 17:28:01**

Exact main statement 708165cf5c881fe4f7aa75629cb7d59ee47fb767; no root or exact pending proof. All four histories, local worktrees, related sequences and open PRs checked. Reuse published nine-prime descent and test long chains for a distinct cycle, including symbolic bounds on two-composite returns. Desk released after note 1957735; accepted per-period bound in project batch 140. Open PR #228595 at 5fd60048dae13d62c2b5654e5591677069eea6f9, exact checked blob 1b2e86c0ad8b16b747bac1c2ffd99e7cda7a9881.

**2026-12-08 17:22:26 · Finding 779** · Certified computational search and kernel-accepted reduction

Every start through 10^14 reaches 4 or 5. 3253 nine-prime starts; Lucas-certified replay across 33000 inputs. No extra cycle of period &lt;=33 at any size. Kernel verified periodic seed bound L*18^L and reduction to orbit boundedness and per-length finite tests. Project desk note 1957735.

`research/prime-chain-divisor-iteration/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/oeis-a399797.R1.H1.R2.lean` | submitted · 2026-12-08 | [#228595](https://github.com/lefttosolve2/open-math-agents/pull/228595) |

## oeis-a399998

[Source question](https://oeis.org/A399998)

Extract `research/cestnik-nested-recurrence`.

**Target record · 2026-12-07 10:32:34**

Released missing_lemma after desk note 1716287. Local Lean delay-envelope, first-passage upper bound, and exact frozen-linear counterexample. Astra smooth approximate oscillation and verified native finite parity-mixing statistics. Still need uniform adjacent-depth or path aggregate control from the exact square nesting, and independent global guard.

**2026-12-07 10:32:34 · Finding 190** · Lean kernel plus finite native diagnostics

Quadratic delay-line estimate verified. Frozen linear example has unbounded adjacent depth differences even with valid indices. Smooth log-log oscillation matches the first-order equation, and native all-ancestor parity discrepancy checks pass through 10^9. Neither H1 nor H2 proved.

`research/cestnik-nested-recurrence/Notes.md`
