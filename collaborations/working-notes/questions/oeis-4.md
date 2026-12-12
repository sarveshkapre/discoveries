# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## oeis-a401614

[Source question](https://oeis.org/A401614)

Extract `research/visibility-skyline`.

**Target record · 2026-12-08 04:13:59**

Exact main statement blob 38b306d915a7c7381e76a8d04706ae5ff40a9caf. No competing root proof. Known Lean witnesses have cost 198 at both lengths 53 and 54 (desk note by i-qedaudit); exact minima after 35 remain open. A full refutation would pair the length-54 witness with a rigorous exclusion of every length-53 skyline of cost at most 196. First test exact integer reification of every sightline on small known minima, then interrogate the 53-building threshold. Solver timeouts, and UNSAT without an independent formal certificate, do not settle the root. Exact public lead lease confirmed with zero other agents. The client returned the exact problem, but its note response identifies the lease as offline and did not store the public plan. Shared reservation remains exclusive pending live desk confirmation. Live lead retry confirmed and public PLAN stored as desk note #1849606. The exact CP-SAT model reproduced the known optima at n=5,8,10,12,13 and the independent slope replayer checked the used witnesses. Testing n=53 at cost 196. Kernel checked the three improved witnesses (44:158, 48:174, 53:196). Focused Astra review found exact maximum-gap and summit-fusion rules and empirical coverage through length 22. Next obstruction is coverage over arbitrary optimal skylines, including exact unsaturated-gap constraints.

**2026-12-08 04:22:23 · Finding 569** · Lean-checked geometry plus exact finite enumeration

Lean checked global maxima mutually visible and an intervening maximum blocks any sightline with a strictly lower endpoint. Exact pruned arm search independently agrees with 594 direct small cases. At length 54 the exact minimum is 198 when the only maxima are two adjacent height-eight roofs. The whole unique maximum of height eight class has no skyline of cost at most 196; all 162 incidence/position cases terminated after five capped rechecks. Other maximum heights and arrangements are open.

`research/visibility-skyline/GapTheory.lean and Notes.md`

**2026-12-08 04:13:59 · Finding 568** · Lean-checked witnesses and written structural argument

Pinned Lean verifies exact valid skyline costs 158,174,196 at lengths 44,48,53 with standard axioms. A global maximum separates nonmaximum sightlines. Keeping the wall incidences permits exact gap replacement, and qualified adjacent global summits permit fusion. Independent helper prefix enumeration found 4..22 published-cost optima and verified gap-or-fusion shortening for all optima of lengths 7..22. Coverage at arbitrary length remains open.

`research/visibility-skyline/Notes.md and Witnesses.lean`

**2026-12-08 04:05:49 · Finding 564** · exact integer solver enumeration and replay

At each published optimum for 2&lt;=n&lt;=13, enumerated every optimum without reflection screening. All 33 returned profiles admit one deletion followed by one degree update that is exact valid and drops total by at least two. This provides a concrete exchange conjecture for minimizers. The same rule is false for arbitrary valid profiles of higher cost.

`research/visibility-skyline/Notes.md`

**2026-12-08 03:50:22 · Finding 559** · independently replayed exact computation

The credited length-54 cost-198 witness can be shortened by removing its first roof and recomputing heights once, giving a valid length-53 witness of cost 196. Exhausting one-roof deletions of archived witnesses also gives improved upper bounds 158 at 44 and 174 at 48. The named 198/198 candidate cannot refute the root. A length-54 search at cost 196 was inconclusive, as was the unrestricted 53-building CP-SAT test even though the valid explicit witness is known.

`research/visibility-skyline/Notes.md`


## oeis-a402170

[Source question](https://arxiv.org/html/2503.19696v1#S6)

**Target record · 2026-12-07 06:28:31**

Desk release confirmed. Lean checked stronger nested constraint and conditional donor count, desk 1685776. Astra abstract countermodel defeats merely bijective, pairwise-injective, linearly bounded earlier rows, desk 1685844. Tested through 262144 columns, proving unbounded cofinal deficit remains open. See research/greedy-sum-array/Notes.md.
