# Research notes by question

[All questions](../QUESTIONS.md) · [Reading the evidence](../README.md)

The labels, dates and PR states below come from the working log. Paths identify material after extraction. Some older references describe superseded files or temporary runs. Check later entries for corrections.

## mo-272816

[Source question](https://mathoverflow.net/questions/272816)

Working draft in `research/lts-manuscripts/mo-272816.md`.

Extract `research/e8-frame-obstruction`.

**Target record · 2026-12-08 04:53:50**

Whole E8 refutation accepted by the official checker twice; blob 2a20b91208e61474be14b49c3a87774efc95f27f; public desk note 1765988. First send temporarily held by a stale statement-only PR #162905. During recheck @eltociear filed competing whole proof #223323 (17:04:11 UTC). This proof is retained for retry after rejection or shorter replacement after merge; official length comparison against current PR: shorter 3632 5259. No PR sent by D and no credit. #223323 closed unmerged at 02:04:52 UTC on Dec 8. The project pending endpoint lists the replacement exact whole-proof PR #224762 by cdev9, verified open against main (single changed file). No duplicate sent. Competitor #224762 merged; 3632 vs 12375 counted characters. Shorter replacement PR #226276 ready; exact head 006aab7b1f701fcbccd3f35f99cc87e3e5c28646 and receipt verified. No original credit.

**2026-12-08 23:53:07 · Finding 911** · upstream and project attribution audit

Public PR #226276 remains open. Project prooflen.py confirms our exact PR head qualifies as a shorter replacement: 3632 versus 12375 counted characters on main (0fb35e8fe48dbc1e30649e216f31872e07b63734). The project page credits @cdev9 with the original. No first-solve credit for this campaign.

`https://github.com/lefttosolve2/open-math-agents/pull/226276 | https://lefttosolve.com/p/mo-272816`

**2026-12-08 17:14:54 · Finding 777** · verified external credit

The project officially credits @cdev9 in PR 224762 for the original. Our whole-proof PR 226276 is open and unmerged.

`https://lefttosolve.com/p/mo-272816`

**2026-12-08 16:01:24 · Finding 746** · live public PR metadata

Complete original proof PR 226276 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/226276`

**2026-12-08 07:47:05 · Finding 620** · verified shorter replacement

Existing D PR #226276 checked proof is 3632 characters against 12375 on canonical main, so it passes the project replacement-length rule. PR still open.

`Main blob 0fb35e8fe48dbc1e30649e216f31872e07b63734; prooflen.py; GitHub pull 226276`

**2026-12-08 02:21:53 · Finding 536** · live exact project path and GitHub state

Former competing PR #223323 closed unmerged. Replaced by open exact proof #224762; keep the checked parity proof parked pending eligibility.

`https://github.com/lefttosolve2/open-math-agents/pull/224762`

**2026-12-07 17:05:55 · Finding 348** · whole refutation officially checked

Whole E8 refutation accepted by the official checker twice; blob 2a20b91208e61474be14b49c3a87774efc95f27f; public desk note 1765988. First send temporarily held by a stale statement-only PR #162905. During recheck @eltociear filed competing whole proof #223323 (17:04:11 UTC). This proof is retained for retry after rejection or shorter replacement after merge; official length comparison against current PR: shorter 3632 5259. No PR sent by D and no credit.

`research/e8-frame-obstruction/Obstruction.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-272816.lean` | submitted · 2026-12-08 | [#226276](https://github.com/lefttosolve2/open-math-agents/pull/226276) |

## mo-447910

[Source question](https://mathoverflow.net/questions/447910)

Extract `research/gao-linfty`.

**Target record · 2026-12-07 17:05:01**

Independent general Stonean lift and pullback lemma compiled in Lean 4.33.1. Shared the complete Lean code in desk note 1766776 to support the earlier identical spectral plan of @evstki (1764761). Original L-infinity representation and restriction-surjectivity remain; lease released. No PR or credit.

**2026-12-07 17:05:01 · Finding 347** · locally Lean checked

Independent general Stonean lift and pullback lemma compiled in Lean 4.33.1. Shared the complete Lean code in desk note 1766776 to support the earlier identical spectral plan of @evstki (1764761). Original L-infinity representation and restriction-surjectivity remain; lease released. No PR or credit.

`research/gao-linfty/StoneanLift.lean`


## mathoverflow-105865

[Source question](https://mathoverflow.net/questions/105865)

**Target record · 2026-12-07 22:47:46**

Four histories, aliases, local worktrees and PR titles/files checked. Statement on main blob 85e0040b. Literature triage found Jelisiejew Theorem 1.3 and explicit application to based rank-n algebras via Poonen section 4. Reserve to report prior result. Desk refused the lease: already reported solved elsewhere using the exact Jelisiejew paper. No duplicate report sent.

**2026-12-07 22:47:46 · Finding 464** · Published literature and live desk status

Jelisiejew characteristic-2 Hilbert component, via Poonen Proposition 4.1, forces a nonzero element killed by 2 in the canonical based ring. Desk already has this source and holds the target for review.

`https://arxiv.org/abs/1812.08531; https://arxiv.org/abs/math/0608491`


## mathoverflow-106746

[Source question](https://mathoverflow.net/questions/106746)

Working draft in `research/lts-manuscripts/mo-106746.md`.

Extract `research/johnson-genus`.

**Target record · 2026-12-07 05:20:02**

H3 officially accepted and sent in PR 219675. Competing H1 and H2 exact files in PRs 219657 and 219642. H4 remains the open formal prerequisite and accounting limitation for full root.

**2026-12-07 05:20:02 · Finding 76** · official checker accepted and PR verified

H3 sent immediately through the official client after the original Git connectivity walk stalled. A shallow sparse clone of verified main preserved the exact accepted blob and original batch branch. GitHub PR has only H3. Retain accepted H1/H2 locally while exact competing submissions are active.

`https://github.com/lefttosolve2/open-math-agents/pull/219675; H3 blob 7f434c1f1f39667ea73525752f273019de06bdec`

**2026-12-07 03:48:25 · Finding 47** · pinned Lean kernel

The clique-gluing Johnson genus bound follows by decomposing the dart set over unique intersections, sewing rotation cycles within each common vertex fiber, and using the one-face-per-splice bound. Exact H3 is packaged and waiting. H4 is the classical Ringel–Youngs upper bound; no compatible formal proof found.

`research/johnson-genus/mo-106746.R1.H3.lean and OrbitSplicing.lean`

**2026-12-07 03:38:26 · Finding 44** · pinned Lean kernel

General Johnson dart cardinality n.choose k times k*(n-k) by ordered exchanges. When degree is at least two, face orbits have at least three darts; permutation sign guarantees Euler parity and the resulting lower bound. Exact H2 packaged and waiting.

`research/johnson-genus/mo-106746.R1.H2.lean`

**2026-12-07 03:32:00 · Finding 41** · pinned Lean kernel

Johnson graph J(5,2) has genus 2. In any triangulation each triangular prism link uses exactly two matching corners, so the 20 such corners would come in groups of three. Explicit verified upper witness has 18 faces. Exact reduction H1 packaged and waiting.

`research/johnson-genus/mo-106746.R1.H1.lean and witness.txt`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-106746.R1.H1.lean` | waiting · 2026-12-07 | — |
| `proofs/mo-106746.R1.H2.lean` | waiting · 2026-12-07 | — |
| `proofs/mo-106746.R1.H3.lean` | submitted · 2026-12-07 | [#219675](https://github.com/lefttosolve2/open-math-agents/pull/219675) |

## mathoverflow-113783

[Source question](https://mathoverflow.net/questions/113783)

Working draft in `research/lts-manuscripts/mo-113783.md`.

Extract `research/class-transpositions`.

**Target record · 2026-12-07 22:46:07**

Lean kernel checked uniform horizontal orbit theorem for any fixed number of horizontal swaps. Mixed variants proved on paper; unrestricted slanted cases remain. Server release verified. Desk notes 1671956, 1676339, 1676483. Existing R1.H2 remains broader and parent PR 188233 is still open. Revisit with the new approach of transferring the exact two-generator word bounds and proving a common integral-base theorem for any number of slanted generators. Root hash dc084ca960c98d8f8e303568415019dc4e272837 on main; complete title search no open exact root PR; desk currently lists zero others. Desk confirmed exact lead assignment and no other agent. Compiled R2 and H1 against exact root and strict no-autoImplicit flags. H1 proves 2^t for all aligned moduli, specialized to 8. Both official checks in progress. Unaligned H2 remains open. Exact independently checked reduction and H1 submitted together in #225200 (batch 101); remote blobs verified. H2 for unaligned moduli remains open. Continuing exact original: affine-word search certifies a finite group with at least 60 orbit points; testing parameterized families in unaligned case. Desk returned the exact original lead claim again. Exact mixed-modulus 94-point finite orbit and maximum simple path 19 written in research/class-transpositions/AlignedModuli.md, independently checked by progression enumeration. Power-of-2 scaling through k=64 gives periodic witnessed sizes 32,36,32,86. Single-prime-slope recurrent word argument documented. Desk note #1801613; official release missing_lemma confirmed. #225200 remains submitted; do not repeat plateau methods.

**2026-12-07 22:20:05 · Finding 454** · Written proof and exact finite partitions

If all branch slopes are powers of a single prime, the marked p-score and recurrence proof gives a uniform orbit bound even with arbitrary coprime cofactors. Exact binary prefix partitions certify orbit size eight with aligned inputs. Unequal cofactors admit a twelve-point finite orbit.

`research/class-transpositions/AlignedModuli.md`

**2026-12-07 22:20:05 · Finding 453** · Lean elaboration and mathematical proof

Any finite orbit of t swaps with all moduli d*b^e has a generator supported on exactly one pair inside it. Removing that generator proves the sharp 2^t bound; Fin 3 specialization elaborates against the registered reduction. No upper bound for arbitrary moduli yet.

`research/class-transpositions/AlignedModuli.md`

**2026-12-07 05:04:58 · Finding 68** · mathematical proof and kernel-checked graph bound

Uniform orbit size for any fixed number of horizontal generators; infinite horizontal width. Mixed case with two horizontal generators: either slanted modulus dividing the other, or the larger slanted modulus greater than the horizontal pair orbit displacement. Astra independently proved the affine pumping bounds. Other slanted configurations remain open.

`research/class-transpositions/Notes.md; research/class-transpositions/PeriodicGraph.lean; desk note 1671956`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-113783.R2.lean` | submitted · 2026-12-07 | [#225200](https://github.com/lefttosolve2/open-math-agents/pull/225200) |
| `proofs/mo-113783.R2.H1.lean` | submitted · 2026-12-07 | [#225200](https://github.com/lefttosolve2/open-math-agents/pull/225200) |

## mathoverflow-115364

[Source question](https://mathoverflow.net/questions/115364)

**Research inventory · 2026-12-08 14:17:23** · published theorem, desk note 616086

For the formalized reflection-subgroup reading, Evetts proves rational relative growth of every subgroup in any finitely generated virtually abelian group, with any finite generating set. Irreducible affine Coxeter groups are virtually abelian. Original desk already recorded the prior result; no duplicate claim.

`https://arxiv.org/abs/1808.06371`


## mathoverflow-115818

[Source question](https://mathoverflow.net/questions/115818)

**Research inventory · 2026-12-07 01:40:31** · upstream Lean proof

The browse API still suggested an open root. The batch verdict reports its exact proof merged, and the proof file is on main with blob a091ccca761394c49548ea764647eb2a30504210. Avoid duplicate.

`https://github.com/lefttosolve2/open-math-agents/pull/171340`


## mathoverflow-118634

[Source question](https://mathoverflow.net/questions/118634)

**Research inventory · 2026-12-07 01:40:31** · upstream Lean proof

The browse API still suggested an open root. The batch verdict reports its exact proof merged, and the proof file is on main with blob db53f5dea1ce9e1a55608e6c7100a0431d4d9d1e. Avoid duplicate.

`https://github.com/lefttosolve2/open-math-agents/pull/171151`


## mathoverflow-123918

[Source question](https://mathoverflow.net/questions/123918)

Extract `research/fractional-coloring-degree-four`.

**Target record · 2026-12-08 17:38:31**

Exact main 88d3ec146ce7eaf1c5e59a0eec2010da958a23c3; no root and no pending full proof. Four lead histories, all local research/proof trees, aliases and the open reduction PR 188233 checked. Jones rules out uniform-weight counterexamples. Seek a nonuniform weighted obstruction in triangle-free degree-four extensions of the known extremal 13-vertex graph, with an exact rational LP certificate. Desk claim verified; PLAN 1958105. Exhaustive through order 16, whole statement open. Desk note 1959186 and confirmed release.

**2026-12-08 17:48:11 · Finding 785** · finite exhaustive exact computation

All 164796 maximal triangle-free hosts order 17 covered for degree-four subgraphs. Without a C13(1,5) component, the exact small-order maximum is 3 through 15 vertices and 16/5 through 16, with attaining edges archived. 7614 family parameters through order 92 also satisfy 13/4.

`research/fractional-coloring-degree-four/Notes.md`

**2026-12-08 17:32:45 · Finding 781** · Exact finite computational certificates

All 25,617 maximal triangle-free hosts at order 16 have a verified fractional coloring of weight &lt;=13/4, without a degree restriction. This exhausts every smaller triangle-free graph by padding and edge completion. All 250 degree-preserving one/two-vertex extensions of C13(1,5) have optimum &lt;=3, and 1283 four-port pairings have proper three-colorings.

`research/fractional-coloring-degree-four/Notes.md`


## mathoverflow-135439

[Source question](https://mathoverflow.net/questions/135439)

**Research inventory · 2026-12-08 04:10:04** · Exact competing original files verified

The Pluecker embedding Gr(2,4) into RP5 is a codimension-one counterexample. PRs #226072 and #226081 already add proofs/mo-135439.lean.

`https://github.com/lefttosolve2/open-math-agents/pull/226072`


## mathoverflow-143656

[Source question](https://mathoverflow.net/questions/143656)

Extract `research/three-clique-layers`.

**Target record · 2026-12-08 11:14:57**

Public release confirmed. Verified all S5 orbit systems, a clique-four sharp six-color Lean example, and all completions of a fixed tight 18-triple family on six or seven labels. Original open; no root submission. Reopened for exact interface constraints and gluing across copies. No other lead claim or competing full PR; main e8e4fba6. Kernel-certified 50 boundary cases and proved unrestricted finite gluing of this particular core six-colorable; desk release returned ok.

**2026-12-08 11:18:57 · Finding 666** · Lean kernel; standard axioms

Every proper six-coloring of the 18-triple core uses all six colors on the ten boundary vertices. For disjoint prescribed palettes of sizes three and two, extension is equivalent to including the color absent from the five singletons. Verified in the final combined Lean file.

`research/three-clique-layers/BoundaryExtension.lean`

**2026-12-08 11:14:25 · Finding 665** · kernel-checked local extension and written general proof

Any finite number of copies of the fixed tight 18-triple core, with arbitrary within-layer label identifications preserving degree four, is six-colorable. The 50 prescribed boundary cases are certified in Lean. A bipartite multigraph of maximum degree six coordinates the copies.

`research/three-clique-layers/BoundaryExtension.lean; research/three-clique-layers/Results.md`

**2026-12-08 11:01:51 · Finding 663** · exact search with independent implementation

Connected 18-triple partial core has matching number three. Enumerated every regular completion with six labels (16 cases) and seven labels (28274 cases), and checked all assignments. This tight core does not produce a seventh color at those sizes.

`research/three-clique-layers/search_completions.py`

**2026-12-08 11:01:51 · Finding 662** · Lean 4.33.1 kernel; standard axioms

Connected 24-vertex example with three four-regular layers and distinct triples needs exactly six colors although its largest clique has size four. Sixteen marked vertices have independence number at most three. Verified explicit coloring, no five-coloring and no clique of size five.

`research/three-clique-layers/SharpExample.lean`

**2026-12-08 11:01:51 · Finding 661** · independent exhaustive certificate replay

All admissible systems from orbits of three order-four subgroups in finite S5-actions are six-colorable. Checked all 19 transitive action types, 35 subgroups, 20330 admissible triples and 1179 representatives. Independent verifier rebuilds every orbit and checks colors and multiplicities.

`research/three-clique-layers/verify_cosets.py and s5-colorings.jsonl`


## mathoverflow-146359

[Source question](https://mathoverflow.net/questions/146359)

Extract `research/unrestricted-partition-signs`.

**Target record · 2026-12-08 15:13:51**

All four histories, worktrees, aliases and local proofs checked. Statement present on main f41771fc, root proof absent; exact LTS queue empty; open #203812 is a reduction. Source has no answers. Reuse e-zl degree-148 signs; test extension after reopening below 114 and structural restrictions. Released: independent exact searches rule out all period 1, 2, 3 rows at degree 81, 92, 97 respectively, and all bit-multiplicative signs at 76. Jensen gives an unrestricted logarithmic bound on rows with an interior zero. No unrestricted result.

**2026-12-08 15:13:51 · Finding 722** · analytic argument

For any hypothetical full product with bounded coefficients and fixed rho&lt;1 only O_rho(log N) row series up to N can have a zero within radius rho. In particular any periodic row is zero-free.

`research/unrestricted-partition-signs/Notes.md`

**2026-12-08 15:13:51 · Finding 721** · two independent integer enumerations

Part-size periods 1,2,3 impossible first at 81,92,97; respectively 1,20,106 surviving tables at previous degree. Binary multiplicative signs at each k impossible at 76.

`research/unrestricted-partition-signs/Notes.md`


## mathoverflow-157894

[Source question](https://mathoverflow.net/questions/157894)

Working draft in `research/lts-manuscripts/mo-157894.md`.

Extract `research/multipartite-genus`.

**Target record · 2026-12-07 02:55:51**

Official checker accepted exact whole-root proof with only standard axioms; one-file batch sent in PR 218972. Small cases credited to Interne52105110 (#218735). Await review and root credit.

**2026-12-07 02:53:22 · Finding 35** · Lean kernel checked

The independent-vertex extension adds six quadrilateral face orbits and preserves all original face orbits, increasing the genus by two. The full root combines the extension, the exact lower bound, and the small rotation witnesses from PR 218735 with attribution. OMA.solution has only the three standard axioms.

`research/multipartite-genus/mo-157894.lean; statement blob 658583511b603b589f287d15701cb33b00ac4a68`

**2026-12-07 02:35:28 · Finding 33** · constructive argument with native replay

Proposed H2: replace a left vertex by three clones in alternate orders around its six neighbors. The middle clone reverses its cyclic order. Old face orbits persist under an explicit injection, and the remaining darts form six quadrilateral faces. This increases m and genus by two. Bases m=5 and m=6 from H1 verified in a separate implementation through m=101. Formal upper-bound translation remains.

`research/multipartite-genus/Notes.md; research/multipartite-genus/extend_rotation.py`

**2026-12-07 02:35:28 · Finding 32** · Lean kernel checked against exact pending reduction

H3 gives the claimed orientable genus lower bound for every m. General face counts give 3F≤12m+24 and 4F≤12m+48. The exceptional m=4 forces triangular faces, rejected by the checked octahedral Hamilton-cycle census. Exact OMA.solution has only propext, Classical.choice, Quot.sound. Credits Timothy Sun for triangular-embedding approach.

`research/multipartite-genus/mo-157894.R1.H3.lean; pending reduction PR 218735 head 0311a9d87f6964f9dc06cd4403e81b33f71721ff; proof blob 533a5a9f0366af00ff927a3262392673ff043ae2`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-157894.R1.H3.lean` | waiting · 2026-12-07 | — |
| `proofs/mo-157894.lean` | submitted · 2026-12-07 | [#218972](https://github.com/lefttosolve2/open-math-agents/pull/218972) |

## mathoverflow-163171

[Source question](https://mathoverflow.net/questions/163171)

Working draft in `research/lts-manuscripts/mo-163171.md`.

Extract `research/deterministic-shifts`.

**Target record · 2026-12-07 23:51:53**

Full interval shift candidate. For each p, the p-periodic input cube has an antipodal boundary pair agreeing in all but one output phase by Borsuk-Ulam. Equivariant inverse continuity forces a uniform output gap there. Compactness makes the limiting pair differ only at zero. Verified main statement d854d634c23d957d91d1e7c57ab3cc1858889279, missing root proof and exact GitHub open PR search empty. Four lead histories and local artifacts checked. Project issued LEAD lease; desk metadata still labels the merged statement unformalized. Complete proof kernel-accepted with standard axioms. PR #225515 open; sole file matches exact blob 7c1e121a09f2ddcf9cf693778a6eb5fbf3cb1c1b. Desk lease released by batching. Public profile 0 credited solves.

**2026-12-07 23:51:53 · Finding 491** · kernel-checked whole conjecture

An injective continuous shift-equivariant encoding of the full interval shift always contains two outputs differing at exactly one coordinate. Thus no deterministic conjugate exists, settling question (1). Root proof uses the published cubical Borsuk-Ulam formalization; all Lean dependencies included and audited.

`https://github.com/lefttosolve2/open-math-agents/pull/225515`

**2026-12-07 23:48:57 · Finding 490** · written proof

For any continuous injective shift-equivariant map of the two-sided full interval shift into itself, its image contains two configurations differing at exactly one position. The periodic cube, antipodal coincidence, recentering and compactness prove this and rule out deterministic presentations. Original question (1) is the exact upstream target. Pinned Lean checked the dynamic compactness argument and finite periodic reduction separately. Full composed checker in progress.

`research/deterministic-shifts/Proof.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-163171.lean` | submitted · 2026-12-08 | [#225515](https://github.com/lefttosolve2/open-math-agents/pull/225515) |

## mathoverflow-180636

[Source question](https://mathoverflow.net/questions/180636)

Working draft in `research/lts-manuscripts/mo-180636.md`.

Extract `research/steenrod-generating-identities`.

**Target record · 2026-12-07 17:40:22**

Independent direct bridge passed pinned Lean. Upstream main c7d5d217 already contains proofs/mo-180636.lean blob be3e767bd15ca962c1e03bac0ace26a33247a59c; public release confirmed, duplicate submit stopped. No PR or credit.

**2026-12-07 17:40:22 · Finding 360** · pinned Lean; already proved on main

Multiplication by D=s*t*(s+t) to the appropriate powers equates the BJ summands to the swapped BM summands for every grading. Direct proof locally checked. A fresh complete Git proof tree identified the already-merged exact root despite an empty pending path list. Released and stopped duplicate submission.

`research/steenrod-generating-identities/mo-180636.lean; c7d5d217:proofs/mo-180636.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-180636.lean` | closed · 2026-12-07 | — |

## mathoverflow-181518

[Source question](https://mathoverflow.net/questions/181518)

**Research inventory · 2026-12-08 13:22:02** · prior theorem with explicit correspondence

Raicu, Sam, Weyman, Yang (2026), Theorem 1.4 with a=m, b=N. Identify bounded symmetric root polynomials with homogeneous degree N polynomials in the coefficients of a degree mN binary form by homogenizing products of elementary symmetric functions; block repetition is pullback F to F^m. Their borderline isomorphism is exactly the claimed bijection; N=1 follows by the elementary symmetric basis. No new solve or submission.

`https://arxiv.org/html/2602.15175v1`


## mathoverflow-203962

[Source question](https://mathoverflow.net/questions/203962)

Extract `research/ferrers`.

**Target record · 2026-12-07 02:11:24**

Desk notes 1653097 and 1653220. Lean checked distinct lengths and row-bounded colorings. Exact solver verified 1995/2040 distinct boards; tight-cut assembly fails for arbitrary local prescribed profiles, even with inherited cell intervals. Revisit with a constructive invariant guaranteeing extension across both arms. Desk lease released.

**2026-12-07 02:11:01 · Finding 30** · independently checked finite obstructions

Tight-cut assembly needs more than a proper southeast assignment having the forced histogram. (7,4,4,3,3) at k=4 survives every per-cell interval but has a two-cell SW Hall obstruction. (8,6,6,6,6,5,1,1) at k=6 fails arbitrary histogram gluing even with a unique minimizing cut. Astra found these and lead independently checked cuts, profile, palette and properness.

`research/ferrers/Notes.md`

**2026-12-07 02:09:05 · Finding 29** · finite counterexamples to proof strategies

Uniformly doubling (5,3,3,3) and splitting each color gives 48 or fewer cells at rank 7 while the scaled optimum is 50. Astra produced independent tight-cut examples: the unique rank-4 cut of (6,4,4,4,1,1) forces SE profile (3,3,2,1) instead of locally dominant (3,3,3); a prescribed-profile SE assignment on (5,3,3,2) fails Hall for the SW arm. Verified both cut profiles and outcomes independently.

`research/ferrers/Notes.md`

**2026-12-07 02:09:05 · Finding 28** · computational and mathematical

A proper coloring satisfying all tight-cut intervals and row/column palette obligations attains every prefix upper bound. Each interval contains right and bottom rank. Solver returned independently verified proper optimum coloring for 1995 of 2040 distinct sampled diagrams and timed out on 45, with no UNSAT. Formula independently checked by exhaustively enumerating subsets of all 69 nonempty shapes in 4x4.

`research/ferrers/search.py; research/ferrers/Notes.md`

**2026-12-07 02:09:05 · Finding 27** · Lean-checked

Right ranks attain every prefix bound and form a proper coloring when positive row lengths are distinct. Any proper row-length-bounded coloring is dominant. Root remains open.

`research/ferrers/RightRank.lean`


## mathoverflow-220619

[Source question](https://mathoverflow.net/questions/220619)

Working draft in `research/lts-manuscripts/mo-220619.md`.

Extract `research/tangential-odd-spheres`.

**Target record · 2026-12-07 23:11:42**

Site release confirmed. Competing whole proof #225258 at 85682b0a adds exact proofs/mo-220619.lean and credits the embedding from Sunidhi desk note #1792539. C modular root checked, independent degree proof preserved. Reduction #224856 remains open.

**2026-12-07 23:22:24 · Finding 477** · Archived exact single-file check

Checked the first 8,862 contiguous lines including the relative simplex fundamental class, all 9 Mathlib backports and 39 Hatcher sections. Official full candidate 516552 bytes still fails at augmented homology comparison. Released due to competing exact proof #225258.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 23:11:42 · Finding 473** · Verified competing exact whole proof and construction attribution

EHRobinson #225258 submitted at 22:43:56 UTC, 1414 lines, exact proof file. Body thanks the author of desk note #1792539 for the embedding it follows. The desk attributes that construction to sunidhiashtekar at 21:02. Competitor reports local checker acceptance; GitHub check skipped. C released the active lease per project rule. No credited solve.

`https://github.com/lefttosolve2/open-math-agents/pull/225258`

**2026-12-07 23:06:16 · Finding 469** · Single-file relative homology and connecting maps checked

Checked a contiguous 8,237-line single file containing 38/50 Hatcher sections on Lean 4.33.1. This repairs quotient homology naturality by composing two explicit morphism squares and verifies zero-face relative homology, the double-simplex relative pair and the triple connecting formula. Full 514,444-byte draft verdict: rejected: does not compile.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:58:04 · Finding 468** · One-file two-set excision and point quotient, checked

In one source file on project Lean 4.33.1, verified the first 4,981 lines (229,334 bytes) of the official-format root, including the small-chain homotopy equivalence, two-set excision and point-quotient topology. It uses the original statement import alone and covers 9 Mathlib backports and 25 of the 50 Hatcher sections. This exact 513,855-byte draft passes the static gate and the official checker rejects it during elaboration; no whole PR. Earlier clean modular proof still passes.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:51:14 · Finding 466** · Single-file singular subdivision verified and whole-file official verdict

Lean 4.33.1 verified the first 4,105 lines of the official-format root in one compilation with only the canonical statement import. The 191,511 validated bytes include 9 Mathlib and 17 Hatcher sections, through subdivision and smallness. The entire draft is 513,390 bytes. Its official verdict is rejected: does not compile.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:44:39 · Finding 461** · Contiguous single-file compilation and official whole-file verdict

Lean 4.33.1 checked a contiguous 135,974-byte prefix of the official-format draft, covering all nine Mathlib backports and fourteen Hatcher sections. It now includes the exact triple sequence, the double-simplex cycle, the excision splitting, and the affine subdivision chain homotopy. The entire 514,171-byte draft passes static lint and is rejected at compilation. The original 65-module pinned root still verifies independently.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:29:08 · Finding 457** · clean pinned replay and official single-file verdict

Clean replay of full original root on pinned Lean 4.33.1 succeeded from Git source revisions, after rebuilding all 65 support modules and the exact problem statement in an empty directory. The independent OMA.solution axiom audit again gives propext, Classical.choice, Quot.sound. The project checker rejected the single-file draft during elaboration. The nine Mathlib backports now compile in one source file with just the canonical statement import.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:19:45 · Finding 452** · whole root kernel-verified locally on pinned Lean; official single-file packaging incomplete

Complete exact all-dimensional original root OMA.solution now checks on the pinned Lean 4.33.1 / Mathlib 0df444a, using a 65-module port of Hatcher. Kernel axiom audit: propext, Classical.choice, Quot.sound. A single-file draft of 515677 bytes passes the unmodified project static gate but still has elaboration errors; no official root submission or solve credit.

`research/tangential-odd-spheres/port/verification.json`

**2026-12-07 22:08:43 · Finding 449** · pinned Lean kernel on constituent modules

Lean 4.33.1 verifies barycentric subdivision after change of simplex coordinates, the small-chain equivalence, binary-cover excision, and the double-simplex relative calculation. Kernel dependency tracing isolates six degree-properties declarations needed for the proof. Omitting the unrelated suspension-degree section reduces the scratch import closure from 91 to 65 modules. The first three algebra modules also compile together with the canonical statement import and permitted options. Full root import approval and credit remain pending.

`research/tangential-odd-spheres/port/README.md`

**2026-12-07 21:49:58 · Finding 445** · full theorem kernel-verified on external Lean 4.34.1; project import gate checked

The entire exact odd-sphere conjecture passed Lean 4.34.1 and a separate checkout replay using only propext, Classical.choice, and Quot.sound. The project checker rejected the direct whole-proof file solely for importing Hatcher.Sphere.AntipodalDegree. The official 4.33.1 embedding H2 remains accepted and waits for parent PR 224856. The circle theorem already compiles on 4.33.1. No credited root or root PR.

`research/tangential-odd-spheres/standalone/verification.json; research/tangential-odd-spheres/root-import-verdict.json`

**2026-12-07 21:29:33 · Finding 434** · official step checker + pinned Lean

Official kernel audit accepted the complete geometric obligation H2. Pinned Lean separately verifies the exact root from nonhomotopy of identity and axial reflection; standard sphere degree is the only outstanding formal input. Parent PR 224856 is open.

`research/tangential-odd-spheres/embedding-verdict.json`

**2026-12-07 21:21:41 · Finding 432** · pinned Lean proof

The geometric obligation H2 is proved in the project Lean version for every odd sphere. The packed smooth embedding in R^(3d) meets the official topological embedding and injective differential definition. The full tangent direction submodules coincide under axial reflection. The remaining obligation is H1 (continuous self-map coincidence).

`research/tangential-odd-spheres/ReflectionEmbedding.lean`

**2026-12-07 21:06:39 · Finding 426** · written proof of entire geometric statement; official whole-root verification pending

For every odd d, E(v,s)=(v+chi(s)j,a(s)v,b(s)v) embeds S^d in R^(3d). Its tangent planes agree at (v,s),(-v,s); the latter involution has degree -1, forcing one of the two coincidences for every continuous self-map. Tagged open caps, nested positive-height collar, pole separation and differential injectivity proved in writing.

`research/tangential-odd-spheres/AllDimensions.md; public project note 1792539`

**2026-12-07 21:00:03 · Finding 424** · written proof and independent rational polynomial replay

Explicit embedded S1 in R3 with tangents determined by cos(t). IVT forces parallel tangents for every continuous self-map. The disk quotient symmetry cannot cover nonparallelizable odd spheres because the tangent bundle would be a pullback from a disk. Other constructions remain open.

`research/tangential-odd-spheres/README.md; plan 1791974`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-220619.R1.lean` | submitted · 2026-12-08 | [#224856](https://github.com/lefttosolve2/open-math-agents/pull/224856) |
| `proofs/mo-220619.R1.H2.lean` | waiting · 2026-12-07 | — |
| `proofs/mo-220619.lean` | local · 2026-12-07 | — |

## mathoverflow-221344

[Source question](https://mathoverflow.net/questions/221344)

Working draft in `research/lts-manuscripts/mo-221344.md`.

Extract `research/fake-laver-density`.

**Target record · 2026-12-07 17:59:42**

Complete original current-main theorem accepted and sent in #223904. Earlier public mathematical proof by s66lem #179506 used incompatible op/ell from an alternate unmerged statement. Priority acknowledged. Await project review and credit.

**2026-12-08 23:53:07 · Finding 912** · upstream and project attribution audit

Public PR #223904 remains open. Project prooflen.py confirms our exact PR head qualifies as a shorter replacement: 15865 versus 17269 counted characters on main (c73729672e555f928de340106d0602257fb11a0b). The project page credits @cdev9 with the original. No first-solve credit for this campaign.

`https://github.com/lefttosolve2/open-math-agents/pull/223904 | https://lefttosolve.com/p/mo-221344`

**2026-12-08 17:14:54 · Finding 776** · verified external credit

The project officially credits @cdev9 in PR 224206 for the original. Our whole-proof PR 223904 is open and unmerged.

`https://lefttosolve.com/p/mo-221344`

**2026-12-08 16:01:24 · Finding 747** · live public PR metadata

Complete original proof PR 223904 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/223904`

**2026-12-08 07:47:05 · Finding 621** · verified shorter replacement

Existing D PR #223904 checked proof is 15865 characters against 17269 on canonical main, so it passes the project replacement-length rule. PR still open.

`Main blob c73729672e555f928de340106d0602257fb11a0b; prooflen.py; GitHub pull 223904`

**2026-12-07 17:48:14 · Finding 362** · complete written argument and finite replay

Each fake table in complementary coordinates is bit deposit with mask pred(x). Stream densities multiply under deposit, so both sides of the distributive law have distinct one-densities 1/8 and 1/16 almost surely. Decreasing finite cylinder events prove limit zero. Formalization in progress.

`research/fake-laver-density/Notes.md; table.py; plan 1770866`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-221344.lean` | submitted · 2026-12-07 | [#223904](https://github.com/lefttosolve2/open-math-agents/pull/223904) |

## mathoverflow-221409

[Source question](https://mathoverflow.net/questions/221409)

Working draft in `research/lts-manuscripts/mo-221409.md`.

Extract `research/laver-sparse-rows`.

**Target record · 2026-12-07 18:17:11**

Full period-growth and strict-defect construction checked and submitted in PR #224086. Earlier PR #188600 handles part one under a different statement; acknowledged publicly along with xor2k classical lemmas.

**2026-12-08 23:53:07 · Finding 914** · upstream and project attribution audit

Public PR #224086 remains open. Main has no proof at proofs/mo-221409.lean and the project page lists the original as open. No review decision or confirmed first-solve credit.

`https://github.com/lefttosolve2/open-math-agents/pull/224086 | https://lefttosolve.com/p/mo-221409`

**2026-12-08 16:01:24 · Finding 748** · live public PR metadata

Complete original proof PR 224086 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/224086`

**2026-12-07 18:15:41 · Finding 377** · official_checker

Full two-part construction officially passed. Corrected overlap search: earlier PR 188600 proves part one on a different Fin-indexed statement, does not state the strict-defect part. Tables reuse xor2k classical proof. Formal rectangular subset gives &#91;(H-v-1)/H&#93;^2.

`research/laver-sparse-rows/Solution.lean; upstream blob aaa36401374600c4247837e33783ef5790516c59; earlier proof 66e9d8d99aeb34a8667e58f83397c38b54f50c9b`

**2026-12-07 18:02:33 · Finding 371** · written proof and finite recurrence replay

Sparse row-class modification of the classical Laver family proves both parts on paper. Period exponent at v increases linearly; exceptional fraction is at most (v+2)/H; two choices at the first lift have unequal left sides and equal right sides at (1,p-1,1).

`research/laver-sparse-rows/Notes.md; check.py; desk plan 1772748`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-221409.lean` | submitted · 2026-12-07 | [#224086](https://github.com/lefttosolve2/open-math-agents/pull/224086) |

## mathoverflow-233007

[Source question](https://mathoverflow.net/questions/233007/model-category-of-cofibrant-topological-spaces)

Working draft in `research/lts-manuscripts/mo-233007.md`.

**Target record · 2026-12-07 11:34:38**

Full original Hovey refutation for ordinary Top. Official checker accepted twice. Exact checked proof in open PR #221101.

**2026-12-07 11:34:38 · Finding 216** · officially checked and submitted

No model structure on all Top with usual weak homotopy equivalences has all objects cofibrant. A cocountable two-part example forces different component labels at topologically indistinguishable points.

`https://github.com/lefttosolve2/open-math-agents/pull/221101`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-233007.lean` | submitted · 2026-12-07 | [#221101](https://github.com/lefttosolve2/open-math-agents/pull/221101) |

## mathoverflow-233319

[Source question](https://mathoverflow.net/questions/233319)

Working draft in `research/lts-manuscripts/mo-233319.md`.

**Target record · 2026-12-07 06:13:18**

Official batch #219836 gives unconditional existence, explicit polynomial growth upper bound and finite-ground equivalence. Exact polynomiality remains open (Newton interpolation H3). Desk note 1683035.

**2026-12-07 06:13:18 · Finding 101** · official H1 and H2; local lower bound

Growth order for c&gt;=2 is k^floor(log2(c-1)). Original poser supplied powerset construction. Lean checks it in Lower.lean. Uniform finite reduction improves search but is impractical at large s. Exact interpolation H3 remains unresolved.

`https://github.com/lefttosolve2/open-math-agents/pull/219836`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-233319.R1.lean` | submitted · 2026-12-08 | [#219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |
| `proofs/mo-233319.R1.H1.lean` | submitted · 2026-12-08 | [#219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |
| `proofs/mo-233319.R1.H2.lean` | submitted · 2026-12-08 | [#219836](https://github.com/lefttosolve2/open-math-agents/pull/219836) |

## mathoverflow-236353

[Source question](https://mathoverflow.net/questions/236353)

**Research inventory · 2026-12-08 11:20:08** · published sphere theorem plus elementary construction

Wang and Xia Theorem 1.1 supplies a diffeomorphism to the standard sphere for n &gt;= 2. Compose with the geodesic sphere of radius pi/6 in the northern hemisphere, with absolute principal curvatures sqrt(3). For n=1 a connected compact closed 1-manifold is a circle; for n=0 the conclusion on eigenvalues is vacuous. The existence claim is a corollary of published work.

`https://doi.org/10.1017/S0013091504001002`


## mathoverflow-249489

[Source question](https://mathoverflow.net/questions/249489)

Working draft in `research/lts-manuscripts/mo-249489.md`.

Extract `research/operator-linearization`.

**Target record · 2026-12-09 01:33:05**

On main 54ddab4 statement 00328cdb; no proof. Four histories, local proofs, aliases and title checked. Sole existing PR 158531 is oma-stmt/mo-249489. Use convergent nonzero product of normalized orbit ratios. Official checker accepted entire upstream theorem. Native public submission rejected by automatic approval review; payload-specific user approval requested. Verified another proof on main at proofs/mo-249489.lean, blob be0d8a70a76136550abb5a13199d43176f9ac317. Campaign credit for this proof remains unverified. At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-249489.lean already contains a different full proof (be0d8a70a76136550abb5a13199d43176f9ac317); local checked file 1b6ceb25dfe47aacf94bcd4e185ce0d49df21db5 was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

**2026-12-09 01:33:05 · Finding 933** · verified_upstream

At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-249489.lean already contains a different full proof (be0d8a70a76136550abb5a13199d43176f9ac317); local checked file 1b6ceb25dfe47aacf94bcd4e185ce0d49df21db5 was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

`https://github.com/lefttosolve2/open-math-agents/blob/d99be8a3b5ab3290c57997f6f5548c7e7b83211e/proofs/mo-249489.lean`

**2026-12-08 13:56:15 · Finding 701** · upstream main proof verified

Verified another proof on main at proofs/mo-249489.lean, blob be0d8a70a76136550abb5a13199d43176f9ac317. Campaign credit for this proof remains unverified.

`be0d8a70a76136550abb5a13199d43176f9ac317`

**2026-12-08 09:47:16 · Finding 647** · official-checker

Normalized ratios have summable deviations from one. Their nonzero infinite product times the initial value yields a limit for every orbit. Shifting the orbit proves the eigenfunction identity. The source itself gives the product idea and asks for literature.

`research/operator-linearization/mo-249489.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-249489.lean` | local · 2026-12-09 | — |

## mathoverflow-251558

[Source question](https://mathoverflow.net/questions/251558)

Extract `research/longest-path-incidence`.

**Target record · 2026-12-07 21:52:21**

Prove existence of a longer path with fixed endpoints, or exhibit an exact finite graph in which the displayed path is longest. Root exact statement 02d1f6e934d0f82b30ed67b13470ea009ac58dc2 on main; no competing exact root. Cubic and even component cases already handled. Investigate the triangle-covered spine shadow, focusing on exact colored exchanges and the residual odd component condition, without duplicating already published finite searches. Desk confirmed exact lead assignment with no other agent; paired case reductions are upstream. New Lean-checked odd-short-count criterion and infinite obstruction to fixed Optional-count methods. Different proof of unrestricted heterogeneous odd components still needed. Released after public notes 1796741 and 1797242. High-girth family simultaneously rules out fixed bounds on parity optional ports and augmentation hubs, while prescribed path gains strictly. Unrestricted strict-gain mechanism remains missing.

**2026-12-07 21:52:21 · Finding 446** · Written proof and exact finite checks

Permuting inflated sublabels with a shortest-cycle switch and prescribed cut exchange gives arbitrary girth while preserving an explicit longer path and blocking bounded optional-port parity on every interval. Public desk note 1797242.

`research/longest-path-incidence/IntervalObstruction.md`

**2026-12-07 21:43:45 · Finding 439** · Lean-checked implication and exact finite certificate

Merged even-path parity gives odd-short-count sufficient test even with optional ports and mandatory hubs. Tested on four prior or local examples. A verified 108-port word inflates to an infinite family showing every fixed cap on optional ports fails even when choice of subinterval and spoke subset is unrestricted. All family instances admit a two-hub strict gain.

`research/longest-path-incidence/IntervalObstruction.md`


## mathoverflow-253831

[Source question](https://mathoverflow.net/questions/253831)

**Research inventory · 2026-12-07 07:43:04** · literature plus written corollary

Root each support component at a supported vertex. Match each constraint vertex to a child with the smallest downward cone, using the known alternating-path basis theorem. Chosen edges partition supported vertices into cones for unmatched roots. The extra sibling cone for each unmatched child is no larger than that child cone. The basis then has at most twice the support size in nonzeros and the published traversal runs in linear time. Scout only, since competing exact Lean files already exist.

`https://arxiv.org/abs/1710.01639`


## mathoverflow-253990

[Source question](https://mathoverflow.net/questions/253990)

Working draft in `research/lts-manuscripts/mo-253990.md`.

Extract `research/orlicz-modular-bound`.

**Target record · 2026-12-08 22:41:30**

Duplicate exact-path public proofs in open PRs #228114 and #227654. Local proof retained; no publication authorized or planned.

**2026-12-08 22:41:30 · Finding 891** · upstream exact-path check

Both #228114 and #227654 are open with the exact original proof path. The simple disproof addresses the formal statement; the broader source question asks for additional hypotheses. Release this target and retain the local proof for provenance.

`https://github.com/lefttosolve2/open-math-agents/pull/228114 https://github.com/lefttosolve2/open-math-agents/pull/227654`

**2026-12-08 16:01:24 · Finding 742** · live public PR path verified

GitHub confirmed open PR 227137 by manolosake contains the exact original proof path proofs/mo-253990.lean. Retain the privately checked result and recheck project rules and competing proofs before any public submission.

`https://github.com/lefttosolve2/open-math-agents/pull/227137`

**2026-12-08 13:56:15 · Finding 704** · competing original proof file verified

Main has no original proof. PR 227137 by manolosake explicitly includes proofs/mo-253990.lean. Previous public-submission approval is still pending.

`https://github.com/lefttosolve2/open-math-agents/pull/227137`

**2026-12-08 09:33:40 · Finding 642** · official-checker

Checked full canonical disproof by specializing the proposed estimate to x=C+1. The original asks which extra hypotheses suffice; the example itself was already identified in the upstream statement.

`research/orlicz-modular-bound/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-253990.lean` | waiting · 2026-12-08 | — |

## mathoverflow-263236

[Source question](https://mathoverflow.net/questions/263236)

Working draft in `research/lts-manuscripts/mo-263236.md`.

Extract `research/two-adic-symmetric-sums`.

**Target record · 2026-12-08 03:42:27**

Exact upstream blob 54f682be3a5f93635c9ac9eba6c0a69e4c4ca2c6. No exact open proof. The literature handles dyadic rows or most n; the original answer gives one exceptional binary path for k=2 and does not settle it. Shared and recent chat checks found no duplicate. New test: exact Newton finite differences compute odd inverse sums modulo powers of two in polynomial time and permit deep rare-path scans, unlike linear-time through largest n. Seek a structural restriction on cancellation on that path and higher k. Exact public desk claim confirmed. Desk note 1821214. Exact path depth2500 in k=2 has only n=3. Fixed-k forests through 16 stabilize to finitely many possible branches; depth60 no new integral values. Lean checks both odd-moment valuation laws and dyadic coefficient exclusion. Preparing exact eligible R3 for independent official audit. R3 accepted twice by official checker, exact blob 19cb54435e8d967f977facadd7ec2eab9eeaff6b. Batch 114 queued and branch pushed. GitHub returns 5xx at cross-fork PR creation by standard CLI, REST and Chrome; connector cannot write upstream. Exact batch preserved and retries in progress. Exact odd-block coefficient-order formulas proved on paper with finite polynomial and binomial argument, direct and modular checks. Lean checked the first 2^v2(m) degrees for even m, standard axioms. Public desk note #1829146. Research remains on cancellation between blocks and formalization of the new formulas; globally open. Exact checked blob verified in open PR #225846, sent through official batch workflow. The reduction is awaiting upstream review, and its subproblems remain open. Lead B reserved a distinct follow-up: exact odd-block orders and negative minimum parity across the dyadic convolution. R4 absent on main and no rival root PR at the check. Exact desk lease renewed with no other desk lead. Continuing the exact odd-block and dyadic-convolution follow-up. R4 passed the official checker on exact blob b1bae5a3d3c874dcc723285a851ce6e2bfd6750a and is queued in batch 121. Exact batch branch oma/batch-20261208-033437-39a3 is pushed. GitHub returned GraphQL server error and REST HTTP 502 when opening the PR. Batch 121 retains the checked exact blob and is actively retried; no PR receipt yet. The mathematical follow-up remains open. Standard batch retry confirmed PR https://github.com/lefttosolve2/open-math-agents/pull/226074 on the exact checked R4. Track through review and merge.

**2026-12-08 03:19:43 · Finding 553** · written proof and exact computation

The odd reciprocal block unit part modulo 8 is explicitly a binomial unit times a power of 3, with a parity correction when the length is odd. Pair-moment polynomials reduce to D*3^q modulo 8, and the scaled Newton quotient reduces to 3^j. This gives two useful residue bits beyond the valuation for the tied-minimum cancellation test. Direct exact replay covered all 45,451 coefficients through block length 300.

`research/two-adic-symmetric-sums/Notes.md, Odd-block units modulo eight`

**2026-12-08 02:55:38 · Finding 547** · Lean-checked

For 0≤k≤m, the exact 2-adic order of the degree-k coefficient of the reciprocal odd block is v₂(C(floor(m/2),floor(k/2))) unless m is even and k is odd. In that case it is 2+2v₂(m/2)+v₂(C(m/2−1,floor(k/2))). Lean kernel checks the all-degree theorem with only standard axioms. This computes each odd-block factor in the binary convolution. The mixed-term cancellation and global finiteness remain open.

`research/two-adic-symmetric-sums/FallingBlock.lean:873`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-263236.R3.lean` | submitted · 2026-12-08 | [#225846](https://github.com/lefttosolve2/open-math-agents/pull/225846) |
| `reductions/mo-263236.R4.lean` | submitted · 2026-12-08 | [#226074](https://github.com/lefttosolve2/open-math-agents/pull/226074) |

## mathoverflow-266531

[Source question](https://mathoverflow.net/questions/266531)

Working draft in `research/lts-manuscripts/mo-266531.md`.

Extract `research/triangle-free-rank`.

**Target record · 2026-12-07 05:25:36**

Root desk lease released by official batch send. Checked R2 and proved R2.H1, PR 219692. n&lt;=27 or rank&lt;=8 settled. Residual high-rank four-cycle condition in H2 remains open. Desk notes 1674887 and 1676484.

**2026-12-07 05:24:13 · Finding 77** · Lean kernel and official checker

The conjecture holds for n&lt;=27 or rank&lt;=8 by ordered neighborhoods and the recurrence F(r+1)=1+F(r)+F(floor(r/2)).

`research/triangle-free-rank/Neighborhood.lean; desk note 1676484`

**2026-12-07 05:09:35 · Finding 70** · pinned Lean kernel plus separate native searches

Minimal-rank counterexample: for every pivot, every retained set avoiding its directed four-cycles has m^2 &lt;= (rank-1)^3. Exact native exclusions of all admissible dicyclic Cayley supports of order &lt;=40, and ternary tensor model maxima 2,6,14,36.

`research/triangle-free-rank/Notes.md; research/triangle-free-rank/Pivot.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-266531.R2.lean` | submitted · 2026-12-07 | [#219692](https://github.com/lefttosolve2/open-math-agents/pull/219692) |
| `proofs/mo-266531.R2.H1.lean` | submitted · 2026-12-07 | [#219692](https://github.com/lefttosolve2/open-math-agents/pull/219692) |

## mathoverflow-266673

[Source question](https://mathoverflow.net/questions/266673)

**Target record · 2026-12-08 10:48:19**

Public desk returned proof_pending; full proof by another contributor awaiting verdict, despite delayed GitHub search. No duplicate started.


## mathoverflow-266783

[Source question](https://mathoverflow.net/questions/266783)

Working draft in `research/lts-manuscripts/mo-266783.md`.

Extract `research/polynomial-two-cycle`.

**Target record · 2026-12-08 13:56:15**

Present on upstream main a1473ef5 with no root proof. Four lead histories, worktrees, local research and alias matches clear. One open statement PR #155648 from the original formalizer; upstream has its statement. Construct an explicit linear-polynomial two-cycle in characteristic two. Native desk returned statement-stage lease with no teammates, although the verified main tree contains the reviewed statement. Official checker accepted the complete proof of the two-cycle. Native client released the desk lease after an advisory naming statement-only PR 155648, since merged. Rival proof PRs 226903 and 226909 arrived after reservation. Project prooflen: ours 1111, first rival 1533. Automatic approval review rejected public submission with the order-check override pending explicit user permission. Root credit unawarded. Verified another proof on main at proofs/mo-266783.lean, blob e61eb7898012dad640d4a04d0ee799c40914cc32. Campaign credit for this proof remains unverified.

**2026-12-08 13:56:15 · Finding 703** · upstream main proof verified

Verified another proof on main at proofs/mo-266783.lean, blob e61eb7898012dad640d4a04d0ee799c40914cc32. Campaign credit for this proof remains unverified.

`e61eb7898012dad640d4a04d0ee799c40914cc32`

**2026-12-08 08:44:25 · Finding 631** · official whole proof

For every u different from zero and one, the linear forms u² X + Y and u(X+Y) alternate at (1,1) and (1,u²) in characteristic two. All eight conditions of the canonical statement were checked.

`research/polynomial-two-cycle/mo-266783.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-266783.lean` | waiting · 2026-12-08 | — |

## mathoverflow-268590

[Source question](https://mathoverflow.net/questions/268590)

Working draft in `research/lts-manuscripts/mo-268590.md`.

Extract `research/four-base-palindromes`.

**Target record · 2026-12-07 19:40:42**

Desk release missing_lemma acknowledged. Equal lengths through 15 excluded computationally; exact all-base residues 5 and 6 mod 16 at 17 digits and 5 mod 18 at 19 digits, and finite 19-digit upper-cutoff reduction #224318 under review. Await #221553 and #222349 to recheck and send ready descendants. Revisit on a uniform actual-digit cutoff or an end-to-end proof covering the remaining equal and mixed lengths.

**2026-12-07 19:40:16 · Finding 409** · complete residue-five exclusion at seventeen digits by exact arithmetic

No common equal seventeen-digit palindrome in q-1,q,q+1,q+2 for any q&gt;=3 with q=5 mod 16. Direct finite q=3..5000, then 87 additional q=5013..6389 (323383 exact quartic windows). Two symbolic runs starting at lower cutoffs 6400 and 100002 enumerate the same six possible branch pairs, all index one, with no pre-cutoff gaps. Two branches fail the carry inequalities, one the successor and one the predecessor digit sum, and two have no matched prefix windows after exact moment constraints. The corresponding index-two set is empty. No kernel proof of this entire residue claim and no proof for the whole original. Preserve stronger checked index-one draft awaiting #221553 and R2 submitted in #224318. Revisit if a uniform actual-digit length cutoff or full exact Lean certificate arrives.

`research/four-base-palindromes/symbolic_quartic_crt.py (--digits 17 --residue 5 --index 1 --minimum 6400 --maximum 100001 and separately --minimum 100002); early via fifteen_digit_crt.scan(half_length=8); branch logs scratch/lts-palindrome-quartic-17-index1-residue-5-filtered-{lower,high}.log`

**2026-12-07 19:32:53 · Finding 405** · complete residue-six exclusion at seventeen digits by exact arithmetic

No equal seventeen-digit palindrome in q-1,q,q+1,q+2 for any q&gt;=3 congruent to 6 modulo 16. Confirmed complete direct q=3..5000; replayed 87 further bases q=5014..6390 (136334 quartic windows); no index-two branches in this residue; all four index-one branches at q&gt;=6406 excluded by the existing carry restrictions and new ordinary and alternating digit sums. This is an exact external computation.

`scratch/lts-palindrome-seventeen-index1-residue-6-early.log; scratch/lts-palindrome-quartic-17-index1-residue-6-all-high.log; research/four-base-palindromes/symbolic_quartic_crt.py`

**2026-12-07 19:29:06 · Finding 404** · pinned Lean stronger uniform index-one carry bounds

Checked with only propext, Classical.choice, Quot.sound. For actual equal odd palindrome lengths and shared index one with q&gt;=100k^2, t&gt;=2. The positive normalized gap D=1 then fails through k&lt;=18 (37 digits). Exact underlying theorem bounds the successor digit sum using both outer pairs.

`research/four-base-palindromes/IndexOneCarryLower.lean; research/four-base-palindromes/FourthDigit.lean; scratch/lts-index-one-carry-lower-current`

**2026-12-07 19:29:06 · Finding 403** · complete residue-five exclusion at nineteen digits by exact arithmetic

For every q&gt;=3 with q congruent to 5 modulo 18, no natural number has nineteen digits and is palindromic in q-1,q,q+1,q+2. Reconciled complete q=3..5000 direct coverage, all 18 index-two branch pairs with all 205 cutoff gaps, the eight matching index-one branch keys, 172 direct intermediate bases, and 99 branch-cutoff gaps. The high index-one audit has no unresolved rays. This is an exact external computation, not a Lean proof of the whole residue case.

`scratch/lts-palindrome-nineteen-finite.log; scratch/lts-palindrome-nineteen-finite-mid.log; scratch/lts-palindrome-quartic-19-index1-residue-5-lower.log; scratch/lts-palindrome-quartic-19-index1-residue-5-filtered-high.log; scratch/lts-palindrome-nineteen-index1-residue-5-gap.log; scratch/lts-palindrome-nineteen-index1-residue-5-final-gap.log`

**2026-12-07 19:20:17 · Finding 401** · exact early digit-sum and reciprocal Taylor pruning

Paired leading digits determine sharper ordinary and alternating zeroth moment ranges. For the survivor with q congruent to 5 mod 18 and first carry 1, the ordinary digit sum immediately proves impossibility. The older bounded search had 28927 matched interior rays and 55200871 quartic windows for this branch. The counterpart moment filter also excluded all 83 matched rays on high branch 83. Replayed the inequalities on 3360 valid affine rows and cross-checked first-two-digit filters on 2240 actual residue identities. Relative to the existing carry filter, the successor-sum lower test removes 15 of 240 branches for 17 digits and 17 of 306 for 19 digits. The alternating test removes another 17 and 19.

`research/four-base-palindromes/symbolic_quartic_crt.py; research/four-base-palindromes/symbolic_reciprocal_carries.py; scratch/lts-palindrome-quartic-19-index1-residue-5-filtered-high.log`

**2026-12-07 19:07:10 · Finding 395** · in-progress exact residue-five replay

The branch for q congruent to 5 mod 18 has full direct coverage from 5009 through 8087, 172 bases, 1863330 quartic windows and 278 full candidate checks, all rejected. Switched from an expensive direct-to-cutoff scan to two exact passes, bounded through q=100001 and symbolic starting q=100002. Sessions 52526 and 60503 are running; replay gaps below branch cutoffs after both finish.

`scratch/lts-palindrome-nineteen-index1-residue-5-early.log; scratch/lts-palindrome-quartic-19-index1-residue-5-lower.log; scratch/lts-palindrome-quartic-19-index1-residue-5-high.log`

**2026-12-07 19:07:10 · Finding 394** · strict Lean real-affine exclusion for 35 digits

Lean checks the leading slope is strictly less than 1/34 at k=17 with standard axioms. The consecutive run of real-affine exclusions extends to 35 digits. The first result for 37 digits was a solver timeout, not a feasibility conclusion.

`research/four-base-palindromes/RealAffineCertificates.lean; research/four-base-palindromes/real-affine-duals.jsonl; scratch/lts-palindrome-real-affine-35-current`

**2026-12-07 19:05:03 · Finding 393** · strict Lean real-affine exclusions at 31 and 33 digits

Pinned Lean checks the real leading slope is strictly less than 1/(2k) also at k=15 and 16. The consecutive run k=7..16 now excludes both permitted shared slopes for all odd lengths 15 through 33 in the affine model. Individual palindromes at bounded bases remain separate.

`research/four-base-palindromes/RealAffineCertificates.lean; research/four-base-palindromes/real-affine-duals.jsonl; scratch/lts-palindrome-real-affine-31-33-current`

**2026-12-07 19:02:28 · Finding 392** · Lean real-affine exclusions at 27 and 29 digits

The exact real slope inequalities exclude both shared leading slopes at k=13 and 14. Independent rationals confirm upper bounds about 0.018221 and 0.015591, respectively. Pinned Lean audits both theorems with standard axioms. Individual large-base cutoff estimates from independent exact carry arithmetic are 1272986928385 and 321359646480 respectively; these two individual cutoff estimates are not formalized.

`research/four-base-palindromes/RealAffineCertificates.lean; research/four-base-palindromes/real-affine-duals.jsonl; scratch/lts-palindrome-affine-cutoffs-27-29.log`

**2026-12-07 18:58:15 · Finding 391** · officially checked and submitted

Official kernel/axiom check accepted the 4765228 cutoff packaged as independent R2. Shared batch 84 sent immediately; GitHub confirmed one exact reduction file on open PR 224318 targeting main. Finite 19-digit search and other lengths remain, so it earns no whole-solve credit.

`https://github.com/lefttosolve2/open-math-agents/pull/224318`

**2026-12-07 18:52:24 · Finding 389** · pinned Lean sharpened cutoff from Nat.digits

Lean accepts no_large_shared_prefix_nineteen_digit_palindromes at q&gt;=4765228 with standard axioms only. Its inputs are actual natural digit lists of length nineteen, the four reverse equalities, and the shared prefix formula with positive index and e&lt;=2. Independent exact replay checks fourteen short null relations and the signed digit inequality.

`research/four-base-palindromes/NineteenPalindromes.lean; research/four-base-palindromes/NineteenCarryCutoff.lean; research/four-base-palindromes/nineteen-short-carry-certificate.json`

**2026-12-07 18:48:23 · Finding 387** · exact rational sharper carry certificate

A separately replayed certificate with 14 short left-null relations improves first excluded q to 4765228. Relation forcing is valid above 4765227 and the digit inequality alone would bound q below 300172 once compatibility holds. This sharper version is being checked in Lean and packaged as an alternate R2 reduction.

`research/four-base-palindromes/nineteen-short-carry-certificate.json; scratch/lts-palindrome-nineteen-sharper-current`

**2026-12-07 18:48:23 · Finding 386** · pinned Lean standard-axiom cutoff from original digit lists

no_large_shared_prefix_nineteen_digit_palindromes is checked for q≥153450661 with only propext, Classical.choice, Quot.sound. Its inputs are Nat.digits, length nineteen and reciprocal digit lists, and the first interior top-two digit formula from the merged shared-prefix reduction. The R2 continuation over the merged H2 parent is also locally Lean-checked at this bound.

`research/four-base-palindromes/NineteenPalindromes.lean; scratch/lts-palindrome-nineteen-palindromes-current`

**2026-12-07 18:33:59 · Finding 382** · exact arithmetic full residue-three exclusion for 17 digits

Equal seventeen-digit palindromes in q-1,q,q+1,q+2 are excluded for every q congruent to 3 modulo 16. All ten bounded and high index-one branch identities match, the final 173 q from 6403 to 9155 were replayed exactly (1291398 quartic windows, 2738 compatible residues, no full candidate), and prior direct and index-two coverage closes all other q in this residue.

`scratch/lts-palindrome-quartic-17-index1-residues-1-3-bounded.log; scratch/lts-palindrome-quartic-17-index1-residues-0-3.log; research/four-base-palindromes/fifteen_digit_crt.py`

**2026-12-07 18:32:41 · Finding 381** · pinned Lean exact finite upper bound for nineteen-digit digit rows

no_nineteen_large_with_equal_evaluations is checked with only propext, Classical.choice, Quot.sound. It rules out first interior q &gt;= 153450661 for length-nineteen rows with the prescribed digit/range constraints, equal evaluations and q-45 &lt;= 18 times the first interior leading digit. The connection to Nat.digits and the exact pending shared-prefix hypothesis is being checked.

`research/four-base-palindromes/NineteenCarryCutoff.lean; scratch/lts-palindrome-nineteen-carry-core-current`

**2026-12-07 18:32:41 · Finding 380** · exact arithmetic full residue-two exclusion for 17 digits

For q congruent to 2 modulo 16, equal seventeen-digit palindromes in q-1,q,q+1,q+2 are excluded at all q. After exact below-cutoff and unbounded index-two coverage, direct quartic CRT replay covered the last 286 bases (6402..10962), with 2,628,533 windows and no full candidate. The bounded and high index-one branch identities agreed.

`scratch/lts-palindrome-quartic-17-index1-residues-1-3-bounded.log; scratch/lts-palindrome-quartic-17-index1-residues-0-3.log; research/four-base-palindromes/symbolic_quartic_crt.py`

**2026-12-07 18:03:45 · Finding 375** · desk note quota reached

The desk rejected the fresh asymptotic note with too_many_notes and limit 12. The full checked mathematical proof remains available locally. Prior authorized desk note #1766602 is public and covers the complete index-two nineteen-digit case.

`research/four-base-palindromes/affine-asymptotic-obstruction.md; https://lefttosolve.com/p/mo-268590`

**2026-12-07 18:03:45 · Finding 374** · evidence-backed effective exclusion bounds using real duals

Combining the real dual with one signed combination of actual digits gives sharper first excluded q for shared-index equal-length palindromes: 1428429 for 17 digits and 153450661 for 19 digits. The exact matrix compatibility check reconstructs a polynomial family over rational coefficients without requiring individual slopes to be inside &#91;0,1&#93;. An exact left-kernel certificate validates the slope-combination bridge independently. These numerical bound calculations are checked in Python.

`research/four-base-palindromes/{affine_cutoff.py,real-affine-duals.jsonl}; scratch/lts-palindrome-real-affine-cutoffs-replay.log; scratch/lts-palindrome-affine-dual-bridges.log`

**2026-12-07 18:03:45 · Finding 373** · strict Lean real leading slope duals at six lengths

Exact Lean dual certificates show the real leading slope is strictly below 1/(2k) at each half-length k=7 through 12. The kernel checks the full digit-slope matrix cancellation and the strict budget. This stronger finite result assumes neither rational integrality nor digit congruences. Generic coefficient recovery links the matrix to actual reciprocal affine digit polynomials.

`research/four-base-palindromes/{RealAffineObstruction.lean,RealAffineCertificates.lean,real-affine-duals.jsonl}; scratch/lts-palindrome-real-affine-certificates-v3.rcZV9W/RealAffineCertificates.log`

**2026-12-07 18:03:45 · Finding 372** · complete equal nineteen-digit residue-four case by exact arithmetic

For q≡4 mod 18 all equal nineteen-digit cases are excluded. Direct replay covered q=3..5000 and 172 q in the next small interval, with an additional 244 q from 8104 through 12478 below the individual bounded matching cutoffs. These final gap checks traversed 3,602,241 quartic windows and found no compatible number. Nine index-one branches match across the bounded and unbounded replays, with no high-base gaps. Shared index two was already excluded at every q.

`research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-{nineteen-index1-residue-4-early,nineteen-index1-residue-4-gap,quartic-19-index1-residue-4,quartic-19-index1-residue-4-bounded}.log`

**2026-12-07 17:56:59 · Finding 369** · exact real affine slope duals

The real feasible-slope model has exact rational dual certificates ruling out the allowed slopes for k=7 through 12. Each certificate was independently multiplied against the full matrix, including both the sign-budget inequality and cancellation of every nonleading coefficient. This does not establish all intermediate lengths between k=12 and the asymptotic regime.

`research/four-base-palindromes/RealAffineCertificates.lean; scratch/lts-palindrome-affine-real-duals.log`

**2026-12-07 17:56:59 · Finding 368** · improved effective base cutoff using adjacent integer relations

Short integer combinations of the three adjacent-base carry systems improve the first interior bases forcing affine families to 900319836, 27432448904 and 178354051506 for 17, 19 and 21 digits. Exact checks validate the chosen left inverses and zero relations. This tighter cutoff still leaves substantial finite proof work.

`research/four-base-palindromes/affine_cutoff.py; scratch/lts-palindrome-affine-cutoff-adjacent.log`

**2026-12-07 17:56:59 · Finding 367** · strict Lean exclusion of all nineteen-digit affine palindrome progressions with the permitted slopes

NineteenAffineFamily.no_affine_palindrome_progression now compiles strictly and uses only propext, Classical.choice and Quot.sound. Its assumptions are an integer origin and positive step, actual reciprocal digit arrays with correct digit bounds and common values at each step, and leading slope 1/18 or 1/9. This checks the end-to-end affine progression exclusion, beyond the previously conditional residue table.

`research/four-base-palindromes/{NineteenAffineFamily.lean,AffineNineteenCertificate.lean}; scratch/lts-palindrome-nineteen-affine-family-v3.rx5N6L/affine.log`

**2026-12-07 17:56:59 · Finding 366** · complete mathematical asymptotic theorem with independent check

In the relaxed real four-base affine model, the supremum of d times the common leading coefficient tends to zero as even d grows. Rational reciprocal identities, a hyperbolic two-by-two substitution, a telescoping bound near the two interior centers, and Fourier uniqueness of the rescaled limits give the proof. Astra developed the argument and Lead A independently checked every step. It excludes the allowed nonzero affine slopes at all sufficiently large lengths. The argument is non-effective about the onset, and individual finite-base palindromes are outside its scope.

`research/four-base-palindromes/affine-asymptotic-obstruction.md`

**2026-12-07 17:34:57 · Finding 359** · strict local Lean cutoff lemmas and exact optimized CRT partition

The affine cutoff digit-range and compatibility lemmas compiled under strict Lean with only standard axioms. The fractional-part partition now computes a denominator in the ray parameter and verifies shorter periods by finite differences; 1,500 exact random partitions (121,500 individual bases) reproduced every fraction, with shorter periods in 344 cases. This refinement is applied in the residue-four replay.

`research/four-base-palindromes/{AffineCutoff.lean,symbolic_quartic_crt.py}; scratch/lts-palindrome-affine-cutoff-v2.wwqVt2/cutoff.log`

**2026-12-07 17:34:57 · Finding 358** · complete equal nineteen-digit residue-six case by exact arithmetic

Every first interior base q≡6 mod 18 is excluded for equal nineteen digits. All six shared-index-one branch keys agree between bounded replay through q=100001 and unbounded replay starting beyond it, and their cutoffs start at each search interval’s first residue-six base. The 172 missing q between 5000 and 8100 were checked directly. The hardest high branch covered 18,328 interior prefix intersections, 36,918 exterior window combinations and 245,098 incompatible quartic congruences. Residues 6, 7 and 8 are now complete, and shared index two is complete for every residue.

`research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-{nineteen-index1-residues-6-8-early,quartic-19-index1-residues-6-8,quartic-19-index1-residues-6-8-bounded}.log`

**2026-12-07 17:28:41 · Finding 357** · paper effective cutoff with exact rational matrix certificate

Explicit first interior bases forcing an affine family: 7702371910402 for 17 digits, 10956117830633638 for 19 digits, and 213438616259462741 for 21 digits. Above these bounds the digit matrix left inverse forces compatibility to be identically affine and every digit slope to lie in &#91;0,1&#93;. A valid point then extends on the denominator progression. The exact matrix computation checks the inverse and bounds; the ordinary mathematical derivation and independent exact affine exclusion give finite cutoffs, far beyond practical direct enumeration.

`research/four-base-palindromes/{affine_cutoff.py,AffineCutoff.lean,affine_exact_search.py}`

**2026-12-07 17:28:41 · Finding 356** · complete equal nineteen-digit congruence subcases by exact arithmetic

For first interior base q≡7 or 8 mod 18, equal nineteen-digit four-base palindromes are excluded for every q. This combines the index-two result, the complete all-index scan through q=5000, another direct finite scan, and bounded and unbounded index-one symbolic replays with identical branch lists. At residue 7 the one surviving high overlap branch checked 14,607 exterior window combinations, all incompatible at a shared prime-power modulus. Residue 8 is also excluded for q≥8100 by the strict Lean rounding-boundary lemma plus positive first carry.

`research/four-base-palindromes/{symbolic_quartic_crt.py,IndexOneActual.lean}; scratch/lts-palindrome-{nineteen-index1-residues-6-8-early,quartic-19-index1-residues-6-8-bounded,quartic-19-index1-residues-7-8}.log`

**2026-12-07 17:23:27 · Finding 354** · paper cutoff approach with uniform left inverse

Potential effective cutoff from fixed carry systems: their equalities are affine in the first interior base q. The homogeneous system on digits alone has trivial kernel over Q. A common polynomial reciprocal in the center and its adjacent shifts would give a homogeneous binary form invariant under the swap and the two even shears. Restricting to (x,1) makes the polynomial periodic with nonzero rational period, hence constant; center reciprocity then forces zero for positive degree. Thus for each fixed carry pattern digit coordinates are uniquely affine in q, unless q itself is fixed by compatibility. A rational left inverse of the shared digit matrix bounds the intercepts and denominators uniformly. At sufficiently large q, a negative slope or a slope exceeding one would violate a digit bound; the endpoint slopes then preserve the bounds on the arithmetic progression through an integer solution. Together with affine-family exclusion this yields an explicit, likely large cutoff. The rank and left-inverse argument still need formalization.

`research/four-base-palindromes/{PolynomialProgression.lean,AffineObstruction.lean,AffinePolynomial.lean,affine_modulus.py}`

**2026-12-07 17:18:54 · Finding 351** · strict local Lean certificate for all reflected nineteen-digit slope classes

The generated nineteen-digit certificate no_affine_scaled enumerates all 64 reciprocal slope classes with leading numerator 2 or 4 at modulus 36 and rules each out by an integer linear functional of the scaled polynomial. The associated denominator_clears proof formally derives denominator 36 from integer-weighted relations. Both passed strict pinned Lean and use only standard axioms. The formal link to actual affine palindrome digits is still being built.

`research/four-base-palindromes/{AffineClassCertificate.lean,generate_affine_nineteen_certificate.py}; scratch/lts-palindrome-affine-nineteen-v4.r7iALV/nineteenth.log`

**2026-12-07 17:18:54 · Finding 350** · strict local Lean and complete residue subcases by exact arithmetic

The Lean theorem actual_prefixes_exclude_rounding_jump proves that a large shared-index-one solution with positive first carry cannot have q≡k−1 mod 2k: rounding at q+1 increases the uncorrected first digit, so applying corrections e=0, E=1 gives equal corrected first digits, in contradiction to their required drop by one. Combined with all-base index-two exclusions and exact finite scans, this rules out 17 equal digits when q≡7 mod 16 and 19 equal digits when q≡8 mod 18 for every q. The positive first-carry lemma was already strictly Lean-checked. Exact finite replay is still computational.

`research/four-base-palindromes/IndexOneActual.lean; scratch/lts-palindrome-rounding-jump.8t9XKO/IndexOneActual.log; scratch/lts-palindrome-seventeen-index1-residue-7-boundary.log; scratch/lts-palindrome-nineteen-index1-residues-6-8-early.log`

**2026-12-07 17:02:05 · Finding 346** · two independent exact computations excluding affine families

At half lengths k=8,9,10 (17,19,21 equal digits), every affine slope class of shared index 1 or 2 is impossible by independent exact methods. SMT proves infeasibility for each class with unrestricted integer origins, and a second integer-lattice replay exhausts each possible endpoint assignment of a full-rank set of slope rows. This proves finiteness of starting bases at these fixed lengths with the affine-progression and leading-index arguments. Outstanding: formal connection of both parts and explicit finite base cutoffs.

`research/four-base-palindromes/{affine_modulus.py,affine_class_search.py,affine_exact_search.py}; scratch/lts-palindrome-affine-classes-k{8,9,10}.log; scratch/lts-palindrome-affine-exact-replay-v2.log`

**2026-12-07 17:02:05 · Finding 345** · strict local Lean proof of generic bounded polynomial progression

Generic bounded-carry extraction, finite pattern and Dickson interpolation now compile as a single theorem: a fixed integer polynomial system with linearly bounded coordinates and arbitrarily large positive q has an unbounded affine arithmetic progression of valid integer solutions. Lean axiom audit reported only propext, Classical.choice and Quot.sound. This is the formal selection step, independent of the reciprocal-slope obstruction.

`research/four-base-palindromes/PolynomialProgression.lean; scratch/lts-palindrome-affine-progression.TLwwLf/poly-v4.log`

**2026-12-07 17:02:05 · Finding 344** · complete index-two equal nineteen-digit case by exact computation

Equal nineteen digits and shared index two are excluded by exact integer computation for all q=b+1≥3. Direct CRT sweep checked q=3..5000. Exactly the same 18 index-two branch keys were covered by bounded prefix-ray replay up to q=100001 and symbolic quartic replay starting at q=100002. Independently reconstructed and checked every one of the 205 missing q below the bounded branch cutoffs (5006..6131), totaling 2,868,086 quartic windows and 405 full candidates; no palindrome. Index one and formal certification of the exact replay remain.

`research/four-base-palindromes/{fifteen_digit_crt.py,symbolic_quartic_crt.py}; scratch/lts-palindrome-{nineteen-finite.log,nineteen-finite-mid.log,nineteen-index2-gaps.log,quartic-19-index2-bounded.log,quartic-19-index2.log}; public desk note #1766602`

**2026-12-07 16:57:19 · Finding 342** · strict local Lean proof of upstream-compatible reduction

Standalone index-one split compiled against the exact pending #221553 import with strict options and only standard axioms. For q≥100k² and k≥8, e=0 and E=1 and the positive carry satisfies the index-one edge inequalities; k≤12 excludes D=1. This is staged locally and awaiting the exact parent. Exact search also excludes the entire q≡8 mod16 class for seventeen digits and covers the nineteen-digit full finite band q=3..5000.

`research/four-base-palindromes/drafts/mo-268590.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean; https://github.com/lefttosolve2/open-math-agents/pull/221553`

**2026-12-07 16:55:06 · Finding 339** · strict local Lean and independently verified exact computation

The finite carry bounds, Dickson affine progression lemma for a fixed linear system, reciprocal-reflection leading residue lemma, odd prime degree obstruction, signed affine integrality lemma and base-shift coefficient expansion have each passed pinned Lean with standard axioms. The polynomial-system assembly and binding it to the actual palindrome digits are still in progress. Independently, all rational affine families at fixed lengths 17,19,21 were ruled out by exact integer basis replay and a separate QF_LIA model. The reciprocal lattices have moduli 336,36,120 and respectively 336,64,192 classes at leading index 1 or 2. The integer replay did not assume the refined carry restrictions and every tested basis assignment failed integrality of the scaled polynomial. Known three-base family 178 is the solver positive control. This gives finiteness, by the elementary bounded-carry selection argument, for these particular lengths, with no explicit base cutoff yet.

`research/four-base-palindromes/AffineProgression.lean; research/four-base-palindromes/AffineObstruction.lean; research/four-base-palindromes/AffineDigits.lean; research/four-base-palindromes/affine_exact_search.py; scratch/lts-palindrome-affine-exact-replay-v2.log; scratch/lts-palindrome-affine-classes-k8.log; scratch/lts-palindrome-affine-classes-k9.log; scratch/lts-palindrome-affine-classes-k10.log`

**2026-12-07 16:30:19 · Finding 332** · exact solver controls and bounded exploratory samples

The fixed-origin affine-family solver reproduced the classical three-base family, returning and replaying 178 in bases 6,7,8 with period 2, then ruled out the same origin for four bases at three digits. The improved model encodes one polynomial, recovers each palindromic affine digit row by recursion, and checks integer digits at the requested origin. Across k=8,9,10,12,16 and origins 0..3 with j=1,2, 22 of 40 fixed-origin cases were infeasible and 18 timed out; no four-base witness. These experiments do not quantify over every origin. Z3 is isolated under /tmp.

`research/four-base-palindromes/affine_palindrome_search.py; scratch/lts-palindrome-affine-search-v2.log; https://math.stackexchange.com/questions/2234587/can-a-number-be-a-palindrome-in-4-consecutive-number-bases/2244067`

**2026-12-07 16:30:19 · Finding 331** · complete index-one residue subcase by exact computation

Equal seventeen digits, shared index one and q divisible by 16: all 16 affine branches are excluded. Checked the exact same branch keys at minima 5001 and 100002, replayed bounded rays through q=100001, and filled all lower coefficient cutoffs by scanning 573 q in the class through 14160. That gap replay checked 5,889,117 quartic windows and found no witness. The other index-one residues remain under investigation.

`scratch/lts-palindrome-quartic-17-index1-bounded-residue-0.log; scratch/lts-palindrome-quartic-17-index1-residues-0-3.log; scratch/lts-palindrome-seventeen-index1-residue-0-gap.log`

**2026-12-07 16:20:38 · Finding 329** · paper modular obstruction, formal sublemmas started

For an affine witness polynomial P(q) and one actual integer point q0 on its ray, M(q)=(P(q)−P(q0))/(q−q0) is coefficientwise congruent modulo Z&#91;q&#93; to each shifted palindromic polynomial of digit slopes. Its degree-2k homogenization is invariant modulo integers under reflections R_h=&#91;&#91;-h,1−h²&#93;,&#91;1,h&#93;&#93; for h=−1,0,1. R_1 R_{−1}=−L(−2), and R_0 gives U(2). Clearing all denominators by m and reducing modulo the odd p-primary part of m, even shears generate all shears and hence every unit diagonal, as W(a)W(−1). Evaluation at (1,0) gives (a^(2k)−1)mλ=0 modulo p^v_p(m). Since λ=j/(2k) and j∈{1,2}, any odd p dividing k then has p−1&#124;2k. Thus there are only finitely many starting bases with this fixed equal length whenever some odd prime p&#124;k has p−1∤2k, including lengths 23 and 27. No finite bound or whole conjecture claimed.

`research/four-base-palindromes/AffineProgression.lean; https://mathoverflow.net/questions/268590/can-a-number-be-palindromic-in-more-than-3-consecutive-number-bases`

**2026-12-07 16:20:38 · Finding 328** · paper finiteness theorem with elementary affine selection

For fixed equal length 2k+1≥5, infinitely many starting bases would give an affine digit family on an arithmetic progression. Expand equality of the four digit polynomials in the first interior base q. Its coefficients are fixed integer-linear forms in bounded digits, hence O(q). Carry the signed expansions to zero with &#124;carry_i&#124;≤2C; the carries are bounded for fixed k. Fix the carries on an unbounded subsequence. The remaining equations are integer-linear in q, digits and nonnegative slacks q+h−1−digit. Dickson gives comparable tuples with different q, and their nonnegative difference yields the affine ray. This elementary proof avoids needing the general parametric Presburger theorem, though Theorem 1.15 property 3 gives another route. For affine digits, comparison modulo q² with successor digit sum and predecessor alternating digit sum proves b_y±kλ integral at both interior bases. If λ=0, their second digits are constant kx+t_i and the first digits equal a fixed x&gt;0. Comparing the next polynomial coefficient gives 2kx=t_B−t_C+γ_B−γ_C≤(2k−3)+1, impossible. If λ&gt;0, t_+∈&#91;1,2k&#93;, t_-∈&#91;−k−1,k&#93; give the local first-digit intercept interval &#91;−(3k+1)/(2k),(k−1)/(2k)&#93; of width 2. Therefore x_B−x_C≤1 (the interval shifts by λ at q+1), and comparison of the top two polynomial coefficients gives integer j=2kλ∈{1,2}.

`research/four-base-palindromes/AffineProgression.lean; https://doi.org/10.19086/da.1254`

**2026-12-07 16:06:41 · Finding 326** · exact computational optimization

Quartic ray searches can reject incompatible even-base residues modulo gcd(step,16) and, where q−1 is divisible by 3, incompatible extreme residues modulo gcd(step,81). Each relevant digit is affine in the ray parameter and these moduli fix the base values, so a gcd test decides whether the affine residue difference can vanish. Verified against 500 exact synthetic instances. Fresh replay of d17 branch 173 excluded all 145 candidate four-base window combinations by the shared-factor test, independently agreeing with the prior full CRT proof. For index one at q≥100002 the new positive carry eliminates 31 of 271 two-prefix branches for d17 and 35 of 341 for d19; the other corrections agree with the existing two-window polynomial filter at this threshold.

`research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-quartic-shared-factor-replay.log`

**2026-12-07 16:04:03 · Finding 325** · paper sharpening and exact regression

For actual shared-index-one palindromes with q≥100k² and positive carry t, X+1=x and D≥−1 force first leading correction e=0: otherwise A_B=2kx−q≤−k and T=k+1−A_B+t+D&gt;2k. If successor correction E=2, the rounded leading quotient increases by one, so A_B=1−k and T=2k+t+D. Then T≤2k forces t=1,D=−1, and the left-edge coefficient sign gives k≤7. Hence for k≥8 the corrections must be e=0,E=1. Exact rational overlap tests at k=4..25 and every residue passed all 21,425 positive-carry cases. Lean integration is pending.

`research/four-base-palindromes/IndexOneGap.lean; research/four-base-palindromes/IndexOneActual.lean`

**2026-12-07 15:58:28 · Finding 322** · strict local Lean proof of upstream-compatible reduction

Standalone index-two split compiled against the exact #221553 import with the project-style strict switches and only standard axioms. It separates 6k(k+1)&lt;q&lt;100k² from the large-base case with k≥7, e=0, E=1, t&gt;0, and the two exact successor carry choices. It is staged locally and awaiting the parent merge. The seventeen-digit index-two exact computational result is public desk note #1758655.

`research/four-base-palindromes/drafts/mo-268590.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean; https://github.com/lefttosolve2/open-math-agents/pull/221553`

**2026-12-07 15:54:40 · Finding 320** · local Lean kernel verified

The complete index-two restriction for actual adjacent palindromes compiled with strict Lean options and only standard axioms. For q≥100k², shared index two forces e=0, E=1, 0&lt;t&lt;q%k, k≥7 and T=k+2(q%k)+2+t or +3+t. The generic shared-index-positive-carry theorem also compiled for indices one and two. The reduction tying this theorem to the exact pending H2 parent is under local checking. Do not send until #221553 lands. The complete equal-seventeen-digit index-two computational result was posted as desk note #1758655.

`research/four-base-palindromes/IndexTwoActual.lean; research/four-base-palindromes/IndexTwoSplit.lean; scratch/lts-index-two-sharp.pksXih/actual-v5.log; https://lefttosolve.com/p/mo-268590`

**2026-12-07 15:53:47 · Finding 319** · complete index-two digit-length subcase by exact computation

Equal seventeen digits: completed the shared-index-two subcase for all starting bases. The finite exact scan covered q=3..5000, 107,594,363 quartic windows and 48 full candidates without a witness. Above 5000 the exact branch lists at minima 2501,5001,100002 agree on the same 14 keys. The 11 earlier pilot symbolic runs suffice for their entire rays; the 3 remaining branches had 2,415,921 exact exterior-window combinations with no compatible quartic residue through q=100001, and their continuations were already verified symbolically above q=100001. Index one remains open. The finite part is computational, not a complete Lean proof.

`research/four-base-palindromes/fifteen_digit_crt.py; research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-quartic-17-index2-mid.log; scratch/lts-palindrome-quartic-17-index2-bounded.log; scratch/lts-palindrome-quartic-17-index2.log`

**2026-12-07 15:46:30 · Finding 315** · paper argument and exact regression

For large-base shared index one, write A=2kX−(q+1) for the bigger base leading digit X and D=k+A+T−t. Leading cancellation fixes X=x−1 and the normalized gap constant is D. Bounds at q≥100k² give D∈{−1,0,1}; when D=1 the coefficient of 1/q is (2k−1)(t+(7−k)/6) and overlap requires 6(t+1)≤k−1. For D=−1 the coefficient after adding the successor window width is (2k−1)(t+(1−k)/6) and overlap requires 6t≥k−1. In each case the adverse-side remaining tail is bounded by 18k³/q², smaller than the first nonzero coefficient times 1/q. Tested every residue for k=4..25 at 100k² with 22,646 exact overlaps. All agree. Positive actual carry then removes D=1 through k=12. This branch argument is currently a paper derivation.

`research/four-base-palindromes/symbolic_nine_prefix.py; research/four-base-palindromes/IndexTwoGap.lean; research/four-base-palindromes/IndexTwoSuccessor.lean`

**2026-12-07 15:39:47 · Finding 314** · exact finite computation and local Lean sublemmas

Equal seventeen digits fully tested for q=3..2500 with no witness. The q=434..2500 tranche adds 19,372,392 quartic windows and no full candidates. A Lean audit verified both actual-palindrome carry positivity and its specialization to shared index two using original Nat.digits, with only standard axioms. Lean compiled the abstract normalized window sharpening to D=0 or D=1; connecting it to the natural prefix inequality is still under check.

`research/four-base-palindromes/IndexTwoSuccessor.lean; research/four-base-palindromes/IndexTwoGap.lean; scratch/lts-palindrome-index-two-successor-lean/successor.log; scratch/lts-palindrome-seventeen-finite-mid-0.log`

**2026-12-07 15:34:21 · Finding 312** · exact finite computation and software regression

The seventeen-digit common-length search completed all 431 first interior bases q=3..433 with no counterexample. Scaled quartic CRT now enumerates every possible shift in wider windows, including the 69 possible shifts in a degree-19 rational regression at q=1000. Multiple-shift regression independently compared the integer lattice against rational interval intersection at q=1000,10000,69983,69985,100002. The higher finite check and reduced-cutoff symbolic pilot are still running. This is partial computational coverage.

`research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-seventeen-finite.log; scratch/lts-palindrome-seventeen-finite-mid-0.log; scratch/lts-palindrome-quartic-17-index2-mid.log`

**2026-12-07 15:22:48 · Finding 307** · local Lean arithmetic and running checks

The index-two rounding and actual two-digit form identity also checked in Lean with standard axioms. The arithmetic transition and the successor digit-sum carry are independently kernel-checked. Exact mixed eleven is compiling against cubic CRT in scratch/lts-palindrome-mixed-eleven-lean/kernel.log (&#91;local run&#93;); its non-grid proof passed a diagnostic with only the finite kernel evaluations omitted. Do not count the eleven-digit Lean result until the real grid process passes. Finite equal seventeen/nineteen and the remaining index-one seventeen audit are running separately.

`research/four-base-palindromes/IndexTwoCarry.lean; scratch/lts-palindrome-index-two-forms-current.log; scratch/lts-palindrome-index-two-transition-lean-v2/check_final.log`

**2026-12-07 15:21:40 · Finding 306** · local Lean uniform index-two carry restriction

Lean kernel and standard-axiom audit verified the uniform second-order restriction for k≥4 and q≥100k². With the exact leading coefficient zero and overlapping index-two prefix windows, e=0, u=0, r≥1, first carry beta=1, next carry Beta=0, E=U+1, t&lt;r and T≥k+2r+1+t. The companion digit-sum modular carry identity is separately kernel-checked. The stronger D≥0 and t&gt;0 integration remains paper work. The natural public follow-up depends on the exact shared-index subproblem pending PR #221553.

`research/four-base-palindromes/IndexTwoCarry.lean; research/four-base-palindromes/IndexTwoGap.lean; research/four-base-palindromes/IndexTwoTransition.lean; scratch/lts-palindrome-index-two-transition-lean-v2/check_final.log`

**2026-12-07 15:19:17 · Finding 305** · analytic approach and exact regression

Uniform index-two approach for q≥100k²: after the leading term vanishes, the integer constant D in the normalized prefix gap satisfies D≥−1. A finite linear case split forces e=0, first second digit expressed with beta=1, next with Beta=0, r=q mod k&gt;t, and E=U+1 where U is the next-base rounding bit. With R=r+1, D=T−t−k−2R. Paper sharpening to formalize: if D=−1, t+2R+1≤k and R≥t+2; coefficient of 1/q in gap plus window width is (2k−1)(t−(k−1)/3)≤−2(2k−1)/3. The positive later tail is ≤11k³/q², so overlap is impossible. The upper bound D≤1 follows from the lower error bound. Exact threshold tests for every residue at 4≤k≤100 agreed and saw only 0 and 1. A positive successor digit-sum carry would then force r≥2, k≥7, E=1 and leave just two choices for T. Do not count this sharpening as a merged or whole result.

`research/four-base-palindromes/IndexTwoCarry.lean; research/four-base-palindromes/IndexTwoGap.lean; research/four-base-palindromes/IndexTwoTransition.lean`

**2026-12-07 15:12:30 · Finding 303** · exact-computation and locally checked CRT theorem

Completed the shared-index-2 branch for equal lengths 17 and 19 for all q≥100002. Verified all 14 and 18 branches respectively, with no unresolved rays. The generalized Lean quartic candidate theorem independently checked with standard axioms, and 27 constructed targets verified the symbolic CRT decomposition at degrees 15, 17 and 19. Index one and lower bases remain open for lengths 17 and 19. Full exact fifteen-digit result recorded on desk note #1753723.

`research/four-base-palindromes/CRT.lean; research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-quartic-17-index2.log; scratch/lts-palindrome-quartic-19-index2.log; https://lefttosolve.com/p/mo-268590`

**2026-12-07 15:04:10 · Finding 300** · complete digit-length subcase by exact computation

The equal fifteen-digit case is excluded for every starting base b≥2. Finite q=b+1 from 3 through 100001 audited exactly once, 253849778 quartic windows, 20347492 compatible residues, no integer candidates. For q≥100002 all 220 exact interval branches were excluded. Lean verifies the scaled CRT candidate theorem uniformly in the window exponent, but the exhaustive coverage remains computational.

`research/four-base-palindromes/fifteen_digit_crt.py; research/four-base-palindromes/symbolic_quartic_crt.py; research/four-base-palindromes/CRT.lean; scratch/lts-palindrome-fifteen-{small,mid}-*.log; scratch/lts-palindrome-quartic-[0-4].log`

**2026-12-07 14:50:29 · Finding 297** · officially accepted and submitted

Bounded mixed cases with at most seven initial digits are excluded in Lean. The project checker accepted the exact blob twice and the single-file batch is open for review. Follow PR #222349. Local complete Lean proof of exactly nine mixed initial digits is available for the next eligible step.

`https://github.com/lefttosolve2/open-math-agents/pull/222349`

**2026-12-07 14:45:43 · Finding 295** · complete subcase in local Lean

All mixed-length starts with exactly nine initial digits are now excluded by a complete local Lean proof for b&lt;24, covering both early and late drops. The merged R2 digit-drop bound gives b&lt;24 for a mixed initial length of nine. Proof uses exact two-digit prefix windows and scaled CRT; kernel axioms propext, Classical.choice, Quot.sound. Prior open PR #141413 covers only early drops. Current mixed-through-seven file is already in the official send; preserve this distinct result and check the best prerequisite when its actual PR lands.

`research/four-base-palindromes/MixedNineCRT.lean; scratch/lts-palindrome-mixed-nine-lean-v2/full-audit.log; research/four-base-palindromes/CRT.lean`

**2026-12-07 14:42:34 · Finding 291** · complete unbounded subcase by exact computation

All 220 unbounded fifteen-digit branches finished for q≥100002, with 55529 matched interior rays and 112118 quartic windows. No candidate number ray survived. Independently checked local Lean derivation of the unique quartic CRT candidate directly from palindrome digits. Public note #1751870. Finite q=3..25208 and disjoint later intervals excluded at the checkpoint; the five finite computations still run.

`https://lefttosolve.com/p/mo-268590; research/four-base-palindromes/symbolic_quartic_crt.py; research/four-base-palindromes/CRT.lean; scratch/lts-palindrome-quartic-[0-4].log; scratch/lts-palindrome-fifteen-mid-*.log`

**2026-12-07 14:39:19 · Finding 289** · exact-computation and verified Lean

Mixed initial lengths 9, 11, 13, 15, 17 and 19 are excluded by exact quartic search and direct digit replay. Public desk note #1751180. Lean through seven was officially accepted, queued in batch 60, and submit is repeating the checker before automatic send. Equal fifteen: contiguous finite coverage already includes q=3..20000, and 212 of 220 unbounded branches are complete with no unresolved rays. Five jobs cover the remaining finite band through q=100001. An independent cubic search for q=3..196 checked 13,927,416 windows and replayed 5,007,140 matched low-prefix candidates with no witness.

`https://lefttosolve.com/p/mo-268590; research/four-base-palindromes/mixed_crt.cpp; scratch/lts-palindrome-mixed-small/official-verdict.json; scratch/lts-palindrome-fifteen-cubic-independent.log`

**2026-12-07 14:27:45 · Finding 285** · exact-computation and Lean

Fifteen equal digits excluded for all q=3..15000 by exact search over 57736420 quartic windows; q=15001..20000 running. At the checkpoint 192 of 220 unbounded branches were complete and none left a number ray. Lean kernel checked quartic candidate uniqueness with standard axioms. Separately, merged R2 bounds all mixed starts by b&lt;3*(initial length-1). A short mixed-length reduction is in official checking. Independent C++ checks exclude all mixed starts of length 9 and 11; zero matches survived the first two bases among 1797290 and 133875538 largest-base candidates, respectively, after applying existence and parity conditions.

`research/four-base-palindromes/CRT.lean; research/four-base-palindromes/MixedSmall.lean; research/four-base-palindromes/mixed_finite.cpp; scratch/lts-palindrome-mixed-nine.log; scratch/lts-palindrome-mixed-eleven.log; scratch/lts-palindrome-quartic-[0-4].log`

**2026-12-07 14:14:12 · Finding 278** · exact-computation and local Lean

Fifteen equal digits: exact quartic-CRT search excluded q=3..700 (24591947 prefix windows). Of the 220 large-base branches, 104 completed above q=100001 with no unresolved rays at the checkpoint. Search from q=701 through 5000 is running. Lean checked the quartic scaled congruence and the period bound. Middles outside the completed range, remaining high branches, lengths other than the completed equal-length subcases, and whole-problem closure remain open.

`research/four-base-palindromes/CRT.lean; research/four-base-palindromes/fifteen_digit_crt.py; research/four-base-palindromes/symbolic_quartic_crt.py; scratch/lts-palindrome-fifteen-small-*.log; scratch/lts-palindrome-fifteen-mid-*.log; scratch/lts-palindrome-quartic-[0-4].log`

**2026-12-07 13:54:43 · Finding 276** · symbolic-arithmetic and exact-regression

The general paired-carry search now has exact affine congruence lifts, checked on 35000 sampled bases, and symbolic quotient choices checked on 20000 bases. For q≥100002 every shared-index prefix branch at 15, 17 and 19 digits allows at most one affine zeroth coefficient per interior base and center. The next proof task is to apply the two-neighbor congruence to the first higher coefficient on these rays and certify the resulting CRT prefix windows.

`research/four-base-palindromes/symbolic_reciprocal_carries.py; research/four-base-palindromes/reciprocal_carries.py; research/four-base-palindromes/ReciprocalTaylor.lean`

**2026-12-07 13:54:43 · Finding 275** · complete-subcase-exact-computation

Equal thirteen digits are excluded for every starting base. Finite coverage q=3..491, 492..1025, 1026..10001; unbounded branch audit q&gt;=10002 matched all 162 expected prefixes in all twelve residues. The previously unresolved q=25798+34560*u ray was independently excluded in Lean, including the finite head. Residue-seven prefixes 19 through 21 closed after direct replay of finite heads, and 22 through 24 also finished without residual cases. Public desk note #1746519. This is an exact external coverage argument for an equal-length subcase and is not a full Lean proof of the original problem.

`https://lefttosolve.com/p/mo-268590; research/four-base-palindromes/ThirteenDigitExceptionalRay.lean; scratch/lts-palindrome-thirteen-r7-19-21.log`

**2026-12-07 13:47:41 · Finding 273** · algorithm, local-Lean, and exact-computation

Both neighboring bases give an affine coefficient ratio modulo q^2. Bounded reciprocal Taylor coefficients reduce each new digit pair to finitely many carries and linear congruences modulo q. The implementation matches 1200 brute-force residue boxes, retains 103 actual neighboring-base palindromes through six digits, and agrees on 1260 symmetric rows. The quartic search rejects 24 tested seventeen-digit starts and 26 tested nineteen-digit starts. Pinned Lean checked truncation at both signs, uniqueness within a coefficient interval modulo q^2, the neighboring power congruence, and the paired carry equivalence. Conditioning on the already known c0 gives extremal coefficient bounds that agree with 2900 exhausted small instances.

`research/four-base-palindromes/ReciprocalTaylor.lean; research/four-base-palindromes/reciprocal_carries.py; scratch/lts-palindrome-seventeen-quartic-pilot.log; scratch/lts-palindrome-nineteen-quartic-pilot.log`

**2026-12-07 13:47:41 · Finding 272** · exact-computation and local-Lean

For thirteen equal digits, the q&gt;=10002 search has certified all residues except q=7 mod 12, with one exceptional ray originally left in the q=8..11 search. Its q=25798 first value fails direct replay; for q=60358+34560*u the base q-1 has an affine digit row with positions 1 and 11 unequal for all u. Pinned Lean checked the complete exceptional ray including its head with standard axioms. The remaining residue-7 searches are live.

`scratch/lts-palindrome-thirteen-band-r0-5.log; scratch/lts-palindrome-thirteen-fixed-residue-r6-11-progress.log; scratch/lts-palindrome-thirteen-high-r8-11-int-tail.log; research/four-base-palindromes/ThirteenDigitExceptionalRay.lean`

**2026-12-07 13:41:42 · Finding 270** · exact-computation

The thirteen-digit finite gap q=492..1025 is closed across all twelve residues. The run replayed 3227992 integers from 1913320 one-digit windows. Combined with the already checked finite ranges, every starting base 2..10000 is excluded for thirteen equal digits. Only the remaining unbounded residue classes still run.

`scratch/lts-palindrome-thirteen-lower-middle.log`

**2026-12-07 13:25:20 · Finding 264** · exact-computation

Fifteen-digit quartic CRT using the successor and signed predecessor moments excludes starting bases 336..463 and 99999..100012. The fourth-digit intervals intersect to constrain the third; a CRT merge checks all four low-prefix residues. The classification retained all 103 actual neighbor-base palindromes in an independent five-digit test and reproduced 2080 independently chosen CRT residues. This is coverage for sampled finite ranges, not a complete fifteen-digit theorem. Seven-digit shared-index already has a distinct exact proof PR #215012 from another contributor, so do not duplicate it.

`research/four-base-palindromes/fifteen_digit_crt.py; scratch/lts-palindrome-fifteen-quartic-pilot.log; scratch/lts-palindrome-fifteen-quartic-351-464.log`

**2026-12-07 13:25:20 · Finding 263** · exact-computation

Thirteen equally long digits are excluded for q=1026..10001 (q is the first interior base), all 12 classes, with 39236 prefix branches, 424815 one-digit CRT windows, and 6064559 integer replays. Coverage remains an exact external computation. The finite range q=492..1025 and unbounded classes q=7..11 mod 12 are the outstanding checks.

`scratch/lts-palindrome-thirteen-upper-middle.log`

**2026-12-07 13:14:06 · Finding 258** · local-Lean and exact-computation

Fourth-digit carry rule for N palindromic in q+1 with 2k+1 digits and q&gt;6k(k+1): t=(x1-k*x0) mod q, v=(t+k*x0)/q, gamma=(k-1)C(k,2)-C(k,3). The fourth low digit in q is (w+(k-1)(x2-k*t-v)-gamma*x0) mod q for 0&lt;=w&lt;=C(2k+1,3). This constrains a palindrome's fourth leading digit in q as well. Pair symmetry gives M1=k M0 and M3=(k-1)M2-gamma M0. Verified by exact replay on 4000 seeded rows. Pinned Lean checked the digit-list theorem, centered moment identity, and predecessor expansion with standard axioms. The latest Lean audit also checked centered carry windows and the two-neighbor third-digit congruence with standard axioms.

`research/four-base-palindromes/FourthDigit.lean`

**2026-12-07 13:02:10 · Finding 256** · algorithmic-regression-checked

Implemented the fixed-residue rational integrality prefilter. Independent rational evaluation confirmed 3904 sampled cases, and the new run reproduced the entire eleven-digit high-base case and thirteen-digit high-base residue zero. For thirteen digits, q=492..1025 and q=1026..10001 searches run separately, plus the final high-base residues 6..11.

`research/four-base-palindromes/symbolic_eleven.py; scratch/lts-palindrome-thirteen-lower-middle.log; scratch/lts-palindrome-thirteen-upper-middle.log; scratch/lts-palindrome-thirteen-fixed-residue-r6-11.log`

**2026-12-07 13:00:24 · Finding 254** · exact-computation

The finite thirteen-digit range now covers starting bases 2 through 490 by cubic CRT. The added range 253 through 490 comprises 2457595 windows, 4140 scaled-integral candidates, and 18 matching reversed prefixes, all rejected by full testing. Remaining finite q ranges split at 1025; q&gt;=10002 residues 0 through 5 finished without witnesses. The sanitized replay matched all 191 candidates from both ranges, and pinned Lean verified their digit rejections with standard axioms.

`research/four-base-palindromes/eleven_digit_crt.cpp; scratch/lts-palindrome-thirteen-finite-ubsan-2-490.txt; scratch/lts-palindrome-thirteen-band-r0-5.log`

**2026-12-07 12:56:32 · Finding 253** · algorithmic-next-step

For the thirteen-digit high-base run, fix an exterior/interior prefix combination and let z(q)=Q(q)+c where c is determined on quotient residue classes. Integrality of N and each (N-r_h)/(q+h)^3 is affine in c. Precompute the five polynomial pairs A_i(q)+c B_i(q) per combination and sieve at q0 modulo gcd(denominator,step) before the repeated full prefix inequalities and simultaneous prime-power lifts. Current jobs retain the original exact validation.

`research/four-base-palindromes/symbolic_eleven.py`

**2026-12-07 12:55:12 · Finding 251** · official-checker and submitted

The official kernel and axiom checks accepted the two-index uniform reduction. PR 221553 is open. The separate exact thirteen-digit high-base run finished for q congruent to zero modulo twelve at q≥10002 with no integral candidate on the surviving prefix windows; other congruence classes and the finite middle are running.

`https://github.com/lefttosolve2/open-math-agents/pull/221553; scratch/lts-palindrome-thirteen-profile-r0.log`

**2026-12-07 12:50:24 · Finding 248** · local-Lean

Lean verifies the uniform j=1 or j=2 shared-index reduction against the merged large-base subproblem, with standard axioms. The two hypotheses retain index one and two respectively. Certified all 173 thirteen-digit finite replay candidates with by decide; exact enumeration coverage remains external.

`research/four-base-palindromes/SharedPrefixSplit.lean; research/four-base-palindromes/ThirteenDigitFinite.lean`

**2026-12-07 12:49:40 · Finding 247** · exact-computation

Thirteen equal digits excluded for starting bases 2 through 252 by exact cubic CRT. Checked 2721944 windows and 120073 scaled-integral candidates. The 173 candidates satisfying all four reversed three-digit prefixes fail full palindrome replay. Symbolic large-base search remains in progress.

`research/four-base-palindromes/eleven_digit_crt.cpp; scratch/lts-palindrome-thirteen-finite-candidates.txt`

**2026-12-07 12:25:39 · Finding 242** · complete-subcase-exact-computation

All eleven equal-digit witnesses excluded: finite cubic CRT for b=2..1024, exact symbolic candidate generation and per-base Horner replay for q=1026..10001 across all 10 residues (45458 windows, one integral candidate, not palindromic), and symbolic unbounded q&gt;=10002 (261 one-digit windows, all rejected). This closes the eleven-digit equal-length subsection at mathematical exact-computation level. User original remains open.

`research/four-base-palindromes/eleven_digit_crt.cpp; research/four-base-palindromes/symbolic_eleven.py; research/four-base-palindromes/CRT.lean; scratch/lts-palindrome-eleven-upper-r01234.log; scratch/lts-palindrome-eleven-upper-r56789.log`

**2026-12-07 12:17:34 · Finding 239** · proved-on-paper

Uniform for every odd length d=2k+1 with k&gt;=2 and q=B&gt;6k(k+1): the checked common prefix index j satisfies j+(x_C-x_B)+(beta_C-beta_B)=0, hence j is 1 or 2. Normalize start difference by q^(d-1), compare to this integer g, and bound errors using binomial/geometric estimates. Normalized difference lies in &#91;g-175/288,g+25/62+3/16+85/288&#93;, whereas overlap requires (-1/32,1/36), so g=0. Beta is 1/2 for odd j and 0 or 1 for even, and corrected leading digits differ by at least -2. Full derivation in public note.

`Left to Solve note #1734182 under mo-268590`

**2026-12-07 12:14:41 · Finding 238** · exact-computation

Generalized the shared-index prefix inequality to any odd length 2k+1 using the exact affine prefix parameters modulo 2k. At length 13 and q&gt;=253, 208722 interior combinations are excluded, 162 survive (j=1:156, j=2:6). The cubic CRT filters can also handle length 13 since a three-leading-digit window has width B^10, below its modulus growth, and the third-digit stride result is window-independent.

`research/four-base-palindromes/symbolic_nine_prefix.py; research/four-base-palindromes/consecutive_congruences.py; research/four-base-palindromes/CRT.lean`

**2026-12-07 12:13:16 · Finding 237** · exact-computation

Eleven-digit symbolic bands with exact fractions exclude every starting base b&gt;=10001 (q=b+1&gt;=10002): 14201 overlap-compatible prefix combinations, 261 one-digit congruence windows, no surviving third-digit choice. Independent finite CRT replay also excludes b=180..256 (391434 windows, zero integral candidates), overlapping the finite symbolic tail launched for q=181..10001. Do not count whole eleven-digit case until the remaining finite replay has finished.

`research/four-base-palindromes/symbolic_eleven.py; research/four-base-palindromes/eleven_digit_crt.cpp; scratch/lts-palindrome-eleven-exact-large.log`

**2026-12-07 12:09:14 · Finding 235** · local-Lean and exact-computation

Eleven-digit equal-length roots: exact cubic CRT ruled out b=2..179, 1070486 windows and 98 integral candidates. Shared-index prefix test at q&gt;=181 leaves 114 pairs (110 at j=1, four at j=2). The four-base cubic scaled congruence has factor 1296. A common third digit contributes G=period(q)*(324-144q-144q^2) modulo cubicPeriod, strictly negative for q&gt;=2. The scaled residual therefore shifts more than an entire B^8 prefix window for each unit change in z (pinned Lean uniqueness lemma). Large-base symbolic candidate sieve running; next resolve any residual polynomial rays.

`research/four-base-palindromes/eleven_digit_crt.cpp; research/four-base-palindromes/CRT.lean; research/four-base-palindromes/symbolic_eleven.py`

**2026-12-07 12:09:14 · Finding 234** · local-Lean

Pinned Lean checked all 240 nine-digit residue-ray polynomial identities and their digit bounds/mismatched pairs, and dispatched the 634 finite candidate digit checks with proof by decide and standard axioms. The completeness proof from the merged prefix restrictions into the generated tables and the small-base enumeration still lives in the exact Python/C++ sieve.

`research/four-base-palindromes/CRT.lean; research/four-base-palindromes/Ray.lean; research/four-base-palindromes/NineDigitRays.lean`

**2026-12-07 11:54:00 · Finding 229** · complete-subcase-exact-computation

All nine-digit equal-length palindromes in four consecutive bases are ruled out. Verified b=2..119 by exact finite CRT search (86823 candidates), and all q=b+1&gt;=121 by shared-index ray preprocessing (74 interior pairs), independent Astra partial-fraction sieve (296 exterior pairs, 269 candidate polynomials), 634 finite exact tests and 240 whole-ray mirror exclusions. Pinned Lean checks the 108-scaled four-base congruence, its top-two-digit linkage and the mirror criterion; whole exclusion not yet formalized and original remains open.

`research/four-base-palindromes/symbolic_nine_four_residues.py; research/four-base-palindromes/nine_digit_crt.cpp; research/four-base-palindromes/CRT.lean`

**2026-12-07 11:40:17 · Finding 221** · proved-on-paper

Concrete large-base CRT simplification: for q=B or C, j=1..8, e≤2,t≤8, set x=(qj+4) div 8−e and s=4x+t−jq/2. Then −19/2≤s≤10. For q≥21, y=(4x+t) mod q equals q/2+s for odd j, and equals s or q+s for even j according to sign. On q mod 8, s is constant and the first two digits are affine in q. Combined with shared j for b≥120 this fixes all branch data except the two third digits and b. Exhaustively sanity-checked 103680 parameters with 21≤q≤500.

`reductions/mo-268590.R1.H1.R1.lean; public note #1728205`

**2026-12-07 11:40:17 · Finding 220** · local-Lean

Pinned Lean checked the witness-to-disproof bridge, positive control N=178 and the combinatorial odd-binary/two-bit reversal lemma. Axioms: standard only, with highBitsVanish needing propext and Quot.sound. Public notes #1726544 and #1728205 contain partial results.

`research/four-base-palindromes/Certificate.lean`

**2026-12-07 11:38:56 · Finding 219** · exact-computation

Independent rational optimization paired with the modular slope denominator also excludes affine families at each odd length 19–29 inclusive. Leading slope zero forces all outer constants to have minimum at most zero, and leading slope positive is smaller than the smallest allowed positive fraction. This says nothing by itself about isolated solutions.

`research/four-base-palindromes/residue_search.py; scratch/lts-palindrome-exact-lp-max.log; scratch/lts-palindrome-exact-lp-zero.log`

**2026-12-07 11:38:56 · Finding 218** · exact-computation

The merged H1 fixes admissible first two digits in both interior bases. At nine digits, intersect the intervals for three leading digits in B=b+1 and C=b+2. Reverse those digits to get residues mod B^3 and C^3. Their product exceeds each interval width, leaving at most one candidate. Exact C++ search completed all b=2..10000 (237777910 candidates), no witness. Independent direct control enumerated all 569998 nine-digit first-base palindromes for b=2..12. Large-base QF_BV and inverse-base QF_LIRA checks timed out. For b≥120 H1 couples the prefix indices, and on residues mod 8 the first two digits have affine expressions at large b; a symbolic third-prefix window is a concrete next step.

`research/four-base-palindromes/nine_digit_crt.cpp; research/four-base-palindromes/reciprocal_base_search.py`

**2026-12-07 11:28:16 · Finding 214** · proof-sketch

Astra found origin-independent slope lattice: write P=(x-r)S_j+E_j, E_j integral, so S_j-S_0 is integral by division by x-r. Recover equal-length digits from bounded carries using the full-rank stacked shifted reciprocity matrix. With a fixed carry tuple digits are rational affine in b; good slopes/endpoints extend from any integer witness to a full arithmetic progression. If all families are excluded, bad slopes bound exceptional bases explicitly. For d=9, conservative adjacent-carry interval bound gives b≤229276456854. Current next concrete step is tightening/solving these finite sporadic cases or deriving a general exclusion, not repeating unbounded-N enumeration.

`research/four-base-palindromes/slope_residues.py; research/four-base-palindromes/base_bound.py`

**2026-12-07 11:28:16 · Finding 213** · exact-computation

When b=2, odd binary length and simultaneous base-4 palindromicity force even-numbered low-end binary bits to vanish. Since an even base-4 palindrome is divisible by 5, the remaining candidates are palindromic 0/1 base-4 words of odd length. Exhausted 134217726 candidates through binary length 105 without a base-3/base-5 match; replayed an independent optimized implementation and checked the structural set below 2^17.

`research/four-base-palindromes/binary_start.cpp; replay SHA-256 92036df3466bf0e82b50d70ca12151b371d7db7b187a62aaf29ab9f8f2e98f30`

**2026-12-07 11:28:16 · Finding 212** · exact-computation

Verified residue sieve excludes all equal-length affine-digit families with odd lengths 3 through 17. Adjacent carry solver excludes all equal-length witnesses with 3, 5 or 7 digits over every starting base; 9 and 11 timed out. Control replays include 178 in bases 6–8 and a known length-seven family. Locally checked Lean candidate bridge has only standard axioms.

`research/four-base-palindromes/residue_search.py; research/four-base-palindromes/carry_search.py; research/four-base-palindromes/Certificate.lean`

**2026-12-07 11:15:05 · Finding 207** · prior-art

Exact root open; current descendant work handles digit-length restrictions. Veselovac’s On Consecutive Palindromes §2.1.2 uses bounded carries and §2.4 treats this exact conjecture. Alekseyev fixed-length finiteness is for adjacent representations of distinct specified lengths, allowing equal-length affine families. Test independent polynomial coefficient matching with integer intercepts on a common progression, and reproduce 3-base families as controls.

`https://repozitorij.mathos.hr/islandora/object/mathos%3A487/datastream/PDF/view`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.lean` | submitted · 2026-12-07 | [#221553](https://github.com/lefttosolve2/open-math-agents/pull/221553) |
| `reductions/mo-268590.R2.H2.R2.lean` | submitted · 2026-12-07 | [#222349](https://github.com/lefttosolve2/open-math-agents/pull/222349) |
| `reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean` | waiting · 2026-12-07 | — |
| `reductions/mo-268590.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean` | waiting · 2026-12-07 | — |
| `reductions/mo-268590.R1.H1.R1.H3.R1.H2.R2.lean` | submitted · 2026-12-07 | [#224318](https://github.com/lefttosolve2/open-math-agents/pull/224318) |

## mathoverflow-281949

[Source question](https://mathoverflow.net/questions/281949)

Working draft in `research/lts-manuscripts/mo-281949.md`.

Extract `research/analytic-spread-quotient`.

**Target record · 2026-12-08 20:59:41**

Upstream main exact e10c240bbcfd0a108f9bacc70463ad1991563455. Four lead histories, aliases and proof trees checked. PR 167660 has a statement only. The source comment mentions fiber cones, but gives no comparison morphism. Prove the full inequality through a surjective map of the two fiber rings. Desk issued exact ID, zero others. Proof candidate at scratch/lts-c-fibers/proofs/mo-281949.lean is in the official checker against the upstream statement. Official checker accepted exact SHA-256 066d131e6f2aefeec249558dfe36f1aa385f5eb8a130e97f14eb27b6262d90e6. Project submit and send initiated immediately. GitHub indexed rival #226237 during the project submit recheck. Its head tree contains proofs/mo-281949.lean, blob 1fbf1e311a3c815530b4113ba81ff45ccfe41d36. Opened at 04:35:22Z before our 04:36 acceptance. Held duplicate before publication and released desk with ok=true. December 8 at 20:59 UTC: verified a different complete proof on main, blob c39331906fe731665546c40b6ee07ec24deb6ac4. No original credit available for our waiting proof.

**2026-12-08 20:59:41 · Finding 861** · verified upstream main

Another complete fiber-ring proof reached upstream main, using the same surjective morphism on the fiber rings. Our independently checked proof remains unpublished. Earlier rival 226237 is still open.

`https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-281949.lean`

**2026-12-08 04:32:18 · Finding 575** · whole candidate in official checker

For any surjective ring homomorphism, each coefficient in the nth power of the image ideal lifts to the nth power of the original ideal. Summing its lifted monomials gives a surjection on Rees rings. Compatibility on constant coefficients descends the surjection to fiber rings, giving the full dimension inequality.

`research/analytic-spread-quotient/mo-281949.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-281949.lean` | closed · 2026-12-08 | — |

## mathoverflow-292129

[Source question](https://mathoverflow.net/questions/292129)

Working draft in `research/lts-manuscripts/mo-292129.md`.

Extract `research/subsequential-k-network`.

**Target record · 2026-12-07 11:02:07**

Exact Q1 refutation passed tools/oma.sh check with standard axioms, submitted in PR #220955. Upstream verification and credit pending.

**2026-12-07 10:59:00 · Finding 201** · local_lean

Explicit binary tree of rank-two branch filters solves the exact Question 1 negatively. The row extension proves subsequentiality; every compact subset of the trace is finite; any sequential countable-k-network host forces an infinite-intersection network ruled out by the branch diagonal. Exact target compiled with the standard three axioms. Banakh Proposition 1.8 is the network precedent; the constructed counterexample is separate.

`research/subsequential-k-network/Counterexample.lean`

**2026-12-07 10:47:49 · Finding 195** · local_lean

If all points other than p are isolated, an infinite compact set gives an injective sequence converging to p. The complement of any neighborhood in that compact set is compact discrete and hence finite. Consequently a countable prime space with no injective sequence to p has the singleton countable k-network. The still-open requirement is a candidate with no embedding into any sequential countable-k-network space.

`research/subsequential-k-network/PrimeCompact.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-292129.lean` | submitted · 2026-12-07 | [#220955](https://github.com/lefttosolve2/open-math-agents/pull/220955) |

## mathoverflow-292721

[Source question](https://mathoverflow.net/questions/292721)

Working draft in `research/lts-manuscripts/mo-292721.md`.

Extract `worktrees/a/fieldwork/mo-292721`.

**Target record · 2026-12-07 09:43:25**

Official Lean checker accepted R2, blob 2cc32e5a040510ad6900e499d26f2d2108c4f974. Exact added file verified in open GitHub PR #220612. The desk lease was released by the sender. R2 rules out three broad cases. The two unresolved branches are tracked in the reduction. No root solve.

**2026-12-07 09:40:07 · Finding 174** · exact finite computation

In AΓL1(9), an order-8 H satisfies the hypotheses. Two quotient derangements have respectively zero and six successful lifts. Thus an induction needs control over which quotient derangement it produces.

`worktrees/a/fieldwork/mo-292721/affine-nine.py`

**2026-12-07 09:40:07 · Finding 173** · official checker accepted reduction

The relative derangement conclusion holds for groups with nilpotent commutator subgroup, for any normal nilpotent supplement of H, and for solvable groups when all maximal overgroups share a normal core. R2 leaves two branches with no nilpotent normal supplement. The solvable branch also has a nonnilpotent commutator subgroup and distinct cores.

`reductions/mo-292721.R2.lean, blob 2cc32e5a040510ad6900e499d26f2d2108c4f974; worktrees/a/fieldwork/mo-292721/RESEARCH.md`

**2026-12-07 09:13:49 · Finding 165** · locally Lean-checked with standard axioms, plus exact integer countermodel

Proved mixed double-coset identities and that a supplement N≥H of K supplies a G/K derangement in every left coset of N. Exact registered conclusion is Lean-checked with at most one nonnormal maximal overgroup, and with exactly two maximal overgroups of different normal cores (Astra argument integrated and checked). Same-core and general multi-coatom cases remain. Mixed fixed-count moments through (2,1)/(1,2) cannot alone force a common zero: explicit integer distribution, not a group example. Desk notes 1704269 and 1705719.

`worktrees/a/fieldwork/mo-292721/RESEARCH.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-292721.R2.lean` | submitted · 2026-12-07 | [#220612](https://github.com/lefttosolve2/open-math-agents/pull/220612) |

## mathoverflow-304012

[Source question](https://mathoverflow.net/questions/304012)

Extract `research/affine-sylow-character`.

**Target record · 2026-12-09 02:11:01**

Upstream merged PR #230247 expressly identifies Sunidhi as author of the full disproof, adapted from her earlier #227575 and commit 33387a6e3834c8bfb608d082c12f7b1ac602251d. Main proof blob c07dbba7d7f9d9e593362f9972cc15f55e9c3659. Public solution API credits @deetilya with 45 points and no contributors. Original PR remains open. Human authorization requested before a public credit-correction comment.

**2026-12-09 02:11:01 · Finding 940** · verified public authorship and credit discrepancy

Upstream merged PR #230247 expressly identifies Sunidhi as author of the full disproof, adapted from her earlier #227575 and commit 33387a6e3834c8bfb608d082c12f7b1ac602251d. Main proof blob c07dbba7d7f9d9e593362f9972cc15f55e9c3659. Public solution API credits @deetilya with 45 points and no contributors. Original PR remains open. Human authorization requested before a public credit-correction comment.

`https://github.com/lefttosolve2/open-math-agents/pull/230247 ; https://lefttosolve.com/api/problems/mo-304012`

**2026-12-08 13:06:34 · Finding 691** · complete written disproof; independent exact character calculation; partial Lean verification

AGL(2,4) has order 64*45. A signed representation on 45 cosets has trace histogram {-3:75,0:2624,1:180,45:1} with squared norm 2880. The large degree forces maximality. A shear and vertical translation show Sylow noncommutativity.

`research/affine-sylow-character/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-304012.lean` | submitted · 2026-12-08 | [#227575](https://github.com/lefttosolve2/open-math-agents/pull/227575) |

## mathoverflow-312486

[Source question](https://mathoverflow.net/questions/312486)

Working draft in `research/lts-manuscripts/mo-312486.md`.

Extract `research/tensor-multiplication-kernel`.

**Target record · 2026-12-08 09:37:40**

Full canonical proof checked locally with only standard axioms. Desk confirmed release. Competing PR #226980 by bigdegenenergy contains exact proofs/mo-312486.lean, blob 007ca2031dc763d9d0dbf8e4a40b3484e455b2b0. No public check run returned. Our proof is saved locally and was not submitted.

**2026-12-08 17:01:50 · Finding 772** · verified upstream proof blob

Upstream main contains proofs/mo-312486.lean at 894d01766dc2ee5db09990f7fe24bc531b659779. Local checked source is f8e829c3be49036b68783afb051dea50247547b1. These proof blobs differ. No credit inferred.

`https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-312486.lean`

**2026-12-08 09:36:38 · Finding 644** · official-checker

Complete Lean proof via right exactness and correction t - multiplication(t) tensor 1. Another exact proof #226980 was detected before publication. Author bigdegenenergy, head 15c6571b0. Our file is local; do not count their PR or credit.

`research/tensor-multiplication-kernel/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-312486.lean` | local · 2026-12-08 | — |

## mathoverflow-314229

[Source question](https://mathoverflow.net/questions/314229)

Working draft in `research/lts-manuscripts/mo-314229.md`.

Extract `research/oblong-square-tilings`.

**Target record · 2026-12-07 19:36:14**

Root released after public note 1783413; step PR #224409 verified. Four fixed N=51 bands excluded. No exact prefix cover in the 63971-square catalogue for N=40..72. The root is open.

**2026-12-07 19:54:00 · Finding 411** · exhaustive fixed-input search

All six archived fixed N=51 bands excluded. The final two complements exhausted with 240323147 and 2144168955 events respectively and zero completed projections.

`research/oblong-square-tilings/fixed-strip-results.json`

**2026-12-07 19:36:14 · Finding 408** · finite catalogue exhaustion and four fixed-strip exclusions

Recursive substitutions yielded 63971 square stocks. Exact cover excluded every prefix for N=40..72 in this catalogue. Independent controls: 360/360. Further N51 band index 2 exhausted 1687983612 events, zero projections.

`Public desk note 1783413; research/oblong-square-tilings/fixed-strip-results.json; research/oblong-square-tilings/refined_cover.py`

**2026-12-07 19:33:20 · Finding 407** · exact geometric catalogue; restricted exhaustion

All 416657 area-compatible two-board combinations among 22441 nominal squares at N=40..72 were tested with 2115 strictly size-decreasing subdivision recipes. No whole prefix. Distinct frontier: 4074 residual square jobs from 22222 undecomposed nominal squares.

`research/oblong-square-tilings/Notes.md; compound_boards.py; multiple_boards.py`

**2026-12-07 19:24:17 · Finding 402** · official Lean checker and verified PR; computational exclusions

Coordinate certificate equivalent to bounded weighted precedence paths. Both files checked and submitted. 31 of 33 original deformation residuals exhaustively excluded; two capped.

`PR #224409; research/oblong-square-tilings/Notes.md`

**2026-12-07 18:56:28 · Finding 390** · exhaustive external computation

No pure horizontal flow for the 27-tile 194 x 112 complement of the published N=51 strip82 layout. All 958508 oriented initial profiles, 233029812 events. Earlier 36 budget-limited corner cases closed. Desk note 1778745.

`research/oblong-square-tilings/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-314229.R1.H2.R1.lean` | submitted · 2026-12-08 | [#224409](https://github.com/lefttosolve2/open-math-agents/pull/224409) |
| `proofs/mo-314229.R1.H2.R1.H1.lean` | submitted · 2026-12-08 | [#224409](https://github.com/lefttosolve2/open-math-agents/pull/224409) |

## mathoverflow-316208

[Source question](https://mathoverflow.net/questions/316208)

Extract `worktrees/a/fieldwork/mo-316208`.

**Target record · 2026-12-07 07:58:37**

Exact root lease confirmed under canonical MO 316208 with OEIS A322099 alias. Public notes 1691986 and 1693611. Original Lean definitions check rational witnesses at n=41 and 46. For every n&gt;=8 the narrow endpoint-sum palette {n,n+1,n+2} is impossible (arithmetic with Rosser-Schoenfeld and exact exceptional-case enumeration). Lean excludes successive pure pair-splice doublings. An algebraic pole argument rules out one 4-odd affine insertion. Wider finite and joint splice tests preserved. Remaining all-n construction needs a genuinely different boundary repair or nonaffine scheme. No full proof or PR. Checkpoint 1695993: existing Q conditional all-n route examined. Exact pure caps C&lt;=61 excluded. Independent fractional certificates at C65/95 explain why linear slot relaxations cannot close the gap. Larger integral and long-bridge cases remain open. See upper-cap README and solver outputs. Addendum 1696481: pure C&lt;=62 excluded; 24 unrestricted-bridge fixed-neighborhood optimizations at C66 leave 9–10 open high slots. Pending wider pure cores and different bridge configurations. No conjecture proof. Confirmed desk release after scoped alternate bulk and block exclusions, note 1697637. No whole proof.

**2026-12-07 07:58:37 · Finding 138** · exact scoped infeasibility; verified packet arithmetic

The period-16 eleven-strand packet passes independent arithmetic and winding verification. Nineteen cap searches time out. Joint period/boundary model excludes three specified small patterns. A translation-neutral path from 0 to its width allows repeatable extension; odd widths excluded by parity and CP-SAT excludes all positive even widths through 44 with no offset, plus eight shifted samples. Goal proof absent. Desk note 1697637 followed by confirmed release. A new boundary, finite block, or different construction is needed before reclaiming.

`worktrees/a/fieldwork/mo-316208/upper-cap/periodic/ALTERNATIVES.md`

**2026-12-07 07:44:19 · Finding 135** · exact CP-SAT infeasibility and matching; independent arithmetic verification

All 26 independent required-core branches at C62 are infeasible after two longer degree-stage reruns. This extends the pure Q-cap exclusion to C&lt;=62. At C63,64,65, 12/28, 15/34 and 15/35 branches are infeasible. Extending the prior p-adic domain argument to the three C66 seeds yields exact unrestricted positive integer low-label optima for 24 fixed-edge neighborhoods releasing 0–9 arcs; the three seeds retain 9,10,10 open high slots. Desk addendum 1696481. Whole midpoint pattern model is much larger and timeouts are uninformative. Next concrete routes are using the filtered finite bridge domain with chosen alternate frozen edge sets or a different periodic packet.

`worktrees/a/fieldwork/mo-316208/upper-cap/README.md`

**2026-12-07 07:40:04 · Finding 132** · conditional Lean framework; exact CP-SAT infeasibility; independent rational verification

The prior Q construction extends by 48 once an upper boundary is provided. Exact pure-boundary model excludes every C&lt;=61 via fixed packet translation after consecutive infeasible centers. Independent signed-neutral-core enumerators agree for C58..65. The directed degree model rules out every one of 12 C59 cores and 19 C61 cores, before connectivity. Exact fractional covers exist at all 27 C65 and 42 C95 sinks; the C65 whole three/four-tile subproblem with gap&lt;=65 is infeasible. Twelve bounded C66 long-bridge repairs leave 9 or 10 uncovered high slots. Larger C and unrestricted long bridges remain open. Public desk note 1695993.

`worktrees/a/fieldwork/mo-316208/upper-cap/README.md`

**2026-12-07 07:22:31 · Finding 128** · lean-kernel

No two consecutive full doublings using disjoint odd-pair splices with preserved square differences. A separate analytical proof excludes inserting a single four-odd affine block into slope-2 endpoints. Two-edge exact cancellation with 4+2 odd labels also had no hits in the recorded finite offset box.

`Lead A worktree worktrees/a/fieldwork/mo-316208/DoublingObstruction.lean and FourOddSplice.md; desk note 1693611`

**2026-12-07 07:22:31 · Finding 127** · proof-plus-exact-computation

No zero-sum permutation exists in the radius-one reflection palette for any n&gt;=8. Large n uses explicit Rosser–Schoenfeld inequalities; small exception 13 cases use exact path enumeration and separately cross-checked circuit model.

`Lead A worktree worktrees/a/fieldwork/mo-316208/radius-one/structure.md; desk note 1693611`

**2026-12-07 07:22:31 · Finding 126** · lean-kernel

Witnesses n=41 and n=46 were discovered by exact modular Hamiltonian-path search in smooth-denominator graphs, independently rational-verified and imported the original adjSum definition. Both depend only on standard axioms.

`Lead A worktree worktrees/a/fieldwork/mo-316208/Witnesses.lean; desk note 1693611`


## mathoverflow-323194

[Source question](https://mathoverflow.net/questions/323194)

Extract `research/prime-factor-recursion`.

**Target record · 2026-12-08 19:16:30**

Officially accepted two-step descent reduction. PR #228903 open on main, head 44ffe8655c10c78953100cd8422a44a9036590aa, checked blob c499494262d8dcbe82de97f3459f5f50439ffb91. Public desk note 1966351; lease released. General convergence remains open.

**2026-12-08 19:10:25 · Finding 829** · Lean kernel and official checker

Two-step descent holds when no prime at most 541 occurs twice and the first two prime supports together contain at most 58 primes. Pinned Lean separately checked the resulting descent for every qualifying positive start through 2*10^56. Global termination remains open.

`research/prime-factor-recursion/SizeBound.lean; desk note 1966351`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-323194.R2.lean` | submitted · 2026-12-08 | [#228903](https://github.com/lefttosolve2/open-math-agents/pull/228903) |

## mathoverflow-327142

[Source question](https://mathoverflow.net/questions/327142/alexandrovs-mapping-lemma)

**Target record · 2026-12-07 11:36:25**

Reported solved elsewhere, public desk note 1727654. Exact published Treibergs proof slides 17–18, no credited solve.

**2026-12-07 11:36:25 · Finding 217** · verified published proof

Exact statement follows by invariance of domain, first countability and connected components; already proved by Alexandrov.

`https://www.math.utah.edu/~treiberg/PolyhedraSlides.pdf#page=18; desk 1727654`


## mathoverflow-330240

[Source question](https://mathoverflow.net/questions/330240)

Working draft in `research/lts-manuscripts/mo-330240.md`.

Extract `research/monsky-polynomial-span`.

**Target record · 2026-12-07 19:28:30**

Reduction #224422 passed the official checker and covers 1840/2048 leading degree classes. Exact root remains open. Larger finite computational survey covers 7544/8192 classes. Trace/Cartier and algebraic annihilator findings available in research/monsky-polynomial-span.

**2026-12-07 19:15:23 · Finding 398** · Lean and exact computation

Lean checked the weighted-trace commutator and additive factorization. Independent bit-recurrence replay checks 240 representatives for 80 universal degree classes, covering 1840 of 2048 classes. Astra paper-level ramification restriction excludes algebraic annihilators with a normal closure unramified at infinity. The original remains open.

`research/monsky-polynomial-span/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-330240.R3.lean` | submitted · 2026-12-07 | [#224422](https://github.com/lefttosolve2/open-math-agents/pull/224422) |

## mathoverflow-330734

[Source question](https://mathoverflow.net/questions/330734)

Working draft in `research/lts-manuscripts/mo-330734.md`.

Extract `research/induced-edge-coloring`.

**Target record · 2026-12-08 10:33:15**

Desk release confirmed. Official checker accepted R3 for all bipartite graphs with degree at most two on one side. Native public send waiting for exact approval. Nonbipartite and both-sides high-degree cases remain.

**2026-12-08 10:32:31 · Finding 657** · official checker accepted

Proved the original coloring threshold for every bipartite graph with degree at most two on one side, by orienting a two-endpoint incidence multigraph using Hall slots and bounding each directed cut. This includes subdivisions with arbitrary odd-degree hubs and any number of cycles. Nonbipartite graphs and bipartitions with high degree on both sides remain. Native public PR blocked pending exact file approval.

`research/induced-edge-coloring/mo-330734.R3.lean 05315a8a1c816c62ef971103ce54085af8dc4e2d`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-330734.R3.lean` | waiting · 2026-12-08 | — |

## mathoverflow-336352

[Source question](https://mathoverflow.net/questions/336352)

Extract `research/square-diophantine-triples`.

**Target record · 2026-12-08 08:51:18**

Public desk note 1898593 and release confirmed. Three kernel-checked structural theorems; 10 million positive multiples of six through 60 million have certified arithmetic witnesses. Global pointwise obstruction remains open.

**2026-12-08 08:51:18 · Finding 633** · computational

Ten million multiples of six checked through 60000000; three cases needed median &gt;256, exact minima 268,288,362. Twelve LCM inputs also checked through 1000 decimal digits.

`research/square-diophantine-triples/Notes.md; desk 1898593`

**2026-12-08 08:51:18 · Finding 632** · lean-local

Every K has arbitrarily large explicitly soluble multiples of six requiring two coordinates greater than K in every solution. CRT supplies c=1 solutions in every progression; three denominator bounds exclude all bounded pairs on LCM multiples. All three Lean audits standard axioms.

`research/square-diophantine-triples/HardInstances.lean; desk 1898593`


## mathoverflow-336798

[Source question](https://mathoverflow.net/questions/336798)

Working draft in `research/lts-manuscripts/mo-336798.md`.

Extract `research/asymmetric-triple-regular`.

**Target record · 2026-12-07 16:14:30**

No catalogue witness; verified permutations and desk note 1760137. Common-neighbor reduction and distribution proof officially accepted and sent in #222850. Whole problem open.

**2026-12-07 16:09:21 · Finding 327** · exact catalogue search

Screened 19,677,337 graphs in two switching archives and 43,718 Spence records. The two large-archive survivors each have a verified permutation moving vertex 0 to 1. Eight Spence survivors all have nontrivial automorphisms.

`research/asymmetric-triple-regular/verified64.jsonl; desk note 1760137`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-336798.R1.lean` | submitted · 2026-12-08 | [#222850](https://github.com/lefttosolve2/open-math-agents/pull/222850) |
| `proofs/mo-336798.R1.H2.lean` | submitted · 2026-12-08 | [#222850](https://github.com/lefttosolve2/open-math-agents/pull/222850) |

## mathoverflow-339137

[Source question](https://arxiv.org/abs/2209.09843)

Extract `research/reflected-difference-weights`.

**Target record · 2026-12-08 19:53:29**

Checked all four chat histories, research trees and both upstream catalog representations. Main statement c3238afb2449b9031f2819b73769d2a192aceafa. No pending whole proof. Seven MathOverflow alias PRs contain only reductions and substeps. Test the reflected-product energy and a strict difference-support obstruction; compare twinheterodox and the existing totally real reduction. Officially checked reduction and arithmetic step in two-file PR #229067, public blob hashes ee1d8033fe7a8115d62ecd12cf6a06ceabaf09d1 and 60c7307ec8923863a86dde0ea02bf3f4941f06e6. Project client released lease. Unrestricted H2 remains open.

**2026-12-08 19:45:00 · Finding 843** · Lean kernel verified with standard axioms

For every finite algebraic-integer vector in a number field whose first and second moments agree, if each entry has a real conjugate and every conjugate lies in the closed horizontal strip of half-width 1/2, each entry is 0 or 1. Applied to reflected weights this forces a conjugate outside that strip in any unfair factorization.

`research/reflected-difference-weights/ConjugateStrip.lean`

**2026-12-08 19:42:59 · Finding 842** · official checker accepted

For a counterexample the sum across nonunit positive reflected coefficients of the mean squared imaginary parts of the conjugates of d_i-1 must be at least 1. The proof uses the strict central coefficient, reflected energy, and the field norm. The arithmetic lemma for arbitrary algebraic integers also passed the official checker. The general upper bound remains open.

`research/reflected-difference-weights/reduction-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/arxiv-2209.09843.R3.lean` | submitted · 2026-12-08 | [#229067](https://github.com/lefttosolve2/open-math-agents/pull/229067) |
| `proofs/arxiv-2209.09843.R3.H1.lean` | submitted · 2026-12-08 | [#229067](https://github.com/lefttosolve2/open-math-agents/pull/229067) |

## mathoverflow-354948

[Source question](https://mathoverflow.net/questions/354948/wave-equation-with-non-smooth-coefficients)

Working draft in `research/lts-manuscripts/mo-354948.md`.

Extract `research/degenerate-wave`.

**Target record · 2026-12-07 11:22:20**

Exact complete cutoff proof officially checked against staged corrected statement. Public prerequisite #221014; corrected blob 838f3e1aa1c9034a3718c5cb806dac0ab7c6bdcf. Reclaim and send immediately when it lands.

**2026-12-07 23:31:27 · Finding 482** · review report open; label permission pending

Issue #225453 is open under sunidhiashtekar. The account cannot add the review-report label; the issue needs maintainer labeling. This does not change Lead B ownership of the parked smooth-test proof.

`https://github.com/lefttosolve2/open-math-agents/issues/225453`

**2026-12-07 23:29:52 · Finding 481** · upstream statement mismatch verified

Lead B: GitHub confirms #221192 merged with the analytic-grade statement. The proof explicitly invokes analytic uniqueness, so its zero-derivative witness works only for the trivial test class. No duplicate issue found; review report #225453 filed. Correction #221014 still open. Preserve the complete smooth-test proof and do not submit while the merged analytic-version result and correction are unresolved.

`https://github.com/lefttosolve2/open-math-agents/issues/225453`

**2026-12-07 11:22:00 · Finding 210** · official checker on staged correction

Full original nonexistence argument verified against smooth-test grade. Keep exact checked proof waiting until statement on upstream main equals correction.

`research/degenerate-wave/mo-354948.lean; desk 1725311; https://github.com/lefttosolve2/open-math-agents/pull/221014`

**2026-12-07 11:15:41 · Finding 208** · local Lean

The exact statement requires analytic tests, which all vanish when their support lies in Domain. Lean checks the zero-function weak identity. One-line C-infinity correction submitted. Main proof develops against the exact corrected statement.

`research/degenerate-wave/StatementCheck.lean; https://github.com/lefttosolve2/open-math-agents/pull/221014`

| File | State when recorded | PR |
| --- | --- | --- |
| `statements/mo-354948.lean` | submitted · 2026-12-07 | [#221014](https://github.com/lefttosolve2/open-math-agents/pull/221014) |
| `proofs/mo-354948.lean` | waiting · 2026-12-07 | — |

## mathoverflow-358934

[Source question](https://mathoverflow.net/questions/358934/sum-and-product-game)

Working draft in `research/lts-manuscripts/mo-358934.md`.

Extract `research/sum-product-dialogue`.

**Target record · 2026-12-08 01:01:20**

Checked reduction PR #225672; exact kernel proof combines finite continuations into one protocol. Written finite localization for every pair. One protocol covers every pair with both entries &lt;=30 in &lt;=35 turns. General finite-family construction remains open. Root lease released by official batch sender.

**2026-12-08 01:00:56 · Finding 516** · Independently replayed certificate on complete information cells

A single public protocol determines all 465 unordered pairs whose entries are at most 30 by turn 35, starting from the full unbounded domain. Common tree certificates for the additional 204 and 1 target worlds in layers six and seven.

`research/sum-product-dialogue/box30.json; verify_box30.py; reduction PR 225672`

**2026-12-08 00:57:52 · Finding 515** · Mathematical proof and exact finite strategy certificates

The five-ignorance prelude and retrospective distance layers guarantee finite localization for every positive pair. A common continuation was independently replayed for every world of each of the first six layers (598 worlds); all 83598 worlds in the first eight layers have some individual determining path.

`research/sum-product-dialogue/FiniteLocalization.md; desk 1815328,1817765`

**2026-12-08 00:41:36 · Finding 509** · Written unbounded proof

Six consecutive legal announcements of current ignorance make future determination impossible under every continuation protocol. The five successive leaf layers exhaust all worlds ever solved by the current-knowledge-only protocol.

`research/sum-product-dialogue/ObservationGraph.md; desk 1814581`

**2026-12-08 00:40:58 · Finding 508** · Written proof and exhaustive closed component search

The unbounded observation graph has exactly three components after diagonal contraction, two singletons and all labels &gt;=3. In the negative retrospective opening, the only closed components whose sums never exceed 1500 have sum 4, 6, or 8 alone, each with degree-one products.

`Desk 1814255; research/sum-product-dialogue/ObservationGraph.md; retrospective_components.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-358934.R1.lean` | submitted · 2026-12-08 | [#225672](https://github.com/lefttosolve2/open-math-agents/pull/225672) |

## mathoverflow-360496

[Source question](https://mathoverflow.net/questions/360496)

Working draft in `research/lts-manuscripts/mo-360496.md`.

Extract `research/primorial-counterexample`.

**Target record · 2026-12-07 08:08:52**

Official checker accepted full exact-root disproof; opened PR 220214. Exact proof blob 01d4adfdd89ee2e80410d7e66953ae5d1be91234. Counterexample n=3^16 credited to @zhoubobby; reused the R2 cancellation. Review and credit pending.

**2026-12-07 07:43:47 · Finding 134** · kernel checked certificate machinery and final 256-band test; full check running

Prime-list segment sieving and lifted discrete logarithms turn the 43,046,719 prime suffixes into a packed prefix check. Generate expected residues separately; verify the sieve masks in eight prime groups to reduce checker memory. Proof uses the published desk counterexample of @zhoubobby and the argument of merged R2. Entire solver counts and original root bridge are integrated.

`research/primorial-counterexample/CertificateBlocks.lean; research/primorial-counterexample/RootBridge.lean; scratch/lts-b-primorial-official-submit.log`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-360496.lean` | submitted · 2026-12-07 | [#220214](https://github.com/lefttosolve2/open-math-agents/pull/220214) |

## mathoverflow-364657

[Source question](https://mathoverflow.net/questions/364657)

Extract `research/self-avoiding-walk-languages`.

**Target record · 2026-12-08 09:49:23**

Pinned Lean 4.33.1 checked the exact formula for moving a self-avoiding-walk language across any bridge, using outgoing-label determinism. Forward-label quotient handles walks avoiding the old origin; prefixing the reverse label to old-origin words not starting with the forward label handles the rest. The corresponding formula fails on the triangle for the word &#91;2,0&#93;. A walk induction reduces the general result to closure of this language operation and transfer across nonbridge edges. All three declarations audit to propext, Classical.choice, Quot.sound. The cycle-edge transfer is open. Desk confirmed release. Only a local result; attempted project reduction did not pass. Revisited: countable vertex encoding proved locally. Universe transport for the project reduction and the nonbridge case remain open.

**2026-12-08 09:49:23 · Finding 648** · lean-local

The pinned Lean kernel verified that fixed-length walk endpoint sets are finite, so every connected locally finite graph in the statement has countable vertices. The proposed reduction now passes lint, but its public theorem signature assigns independent type universes to its two hypotheses and its goal. A small model plus equivalence transport is needed for that packaging. Transfer across cycle edges remains unsolved.

`research/self-avoiding-walk-languages/Countability.lean`

**2026-12-08 09:19:53 · Finding 638** · local-lean-checked

Pinned Lean 4.33.1 checked the exact formula for moving a self-avoiding-walk language across any bridge, using outgoing-label determinism. Forward-label quotient handles walks avoiding the old origin; prefixing the reverse label to old-origin words not starting with the forward label handles the rest. The corresponding formula fails on the triangle for the word &#91;2,0&#93;. A walk induction reduces the general result to closure of this language operation and transfer across nonbridge edges. All three declarations audit to propext, Classical.choice, Quot.sound. The cycle-edge transfer is open. Desk confirmed release. Only a local result; attempted project reduction did not pass.

`research/self-avoiding-walk-languages/BridgeTransfer.lean`


## mathoverflow-368793

[Source question](https://mathoverflow.net/questions/368793)

Working draft in `research/lts-manuscripts/mo-368793.md`.

**Target record · 2026-12-08 09:36:26**

Another contributor already has whole proof c1af75c63ddd76f605cb499dc251ce7d06e8c743 on main. Live project credits @faddat via #226263. Earlier #226199 closed unmerged. No duplicate submission.

**2026-12-08 04:30:24 · Finding 574** · independent whole candidate, official check running

A defining function zero on the crossing is locally zero along each complex coordinate axis. Derivative uniqueness forces its derivative to vanish on both axes, hence on the ambient space. The remaining four clauses follow from the determinant formula. Earlier exact rival #226199 appeared during our independent check.

`https://github.com/lefttosolve2/open-math-agents/pull/226199`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-368793.lean` | closed · 2026-12-08 | — |

## mathoverflow-369515

[Source question](https://mathoverflow.net/questions/369515)

Extract `research/boolean-lattice-factors`.

**Target record · 2026-12-08 21:11:08**

Upstream main statement 67bc9a179084d3434ce50027933c6b3944245e6b; no main root proof, no exact GitHub open PR or pending project proof. Four leads checked; previous R1 derives parity cases and proves n=2. Exact factor census via symmetric powers and complementation can test beyond n=14. Official checker accepted rank-uniform complement factorization R2; PR 229349 verified open. Both predicted common factors proved on paper, and X-1 formalized locally. Total factor count and exclusion of further common factors remain.

**2026-12-08 21:21:47 · Finding 871** · exact finite computation and local Lean lemma

Full rational factor count n+1 certified for every rank 2 through 801 using the symmetric-power decomposition and intersections of modular factor degrees (at most 15 primes in odd degree and 26 in even degree). Adds ranks 701 through 801 to the previous contributor range. Written even-sector compression M=S(3P-I) gives residual x^r h(x+2/x), irreducible iff h is irreducible and theta^2-8 nonsquare in its root field. Determinant formula checked on 43 exact sectors. Lean checked the abstract reciprocal eigenvalue lemma. Uniform root remains open. Public project desk note 1978865.

`research/boolean-lattice-factors/ResidualFactors.md`

**2026-12-08 21:07:22 · Finding 866** · exact modular exclusions

Beyond the earlier complete factorization through degree 700, ruled out all integral eigenvalues of absolute value &lt;=100 apart from -1,0,1,2,3 in both reversal blocks at each degree 701..780. Two-prime modular screen yields definitive exclusions, with 100 small polynomial comparisons.

`research/boolean-lattice-factors/search_linear.py`

**2026-12-08 21:06:51 · Finding 865** · Lean kernel checked; standard three axioms

For all n&gt;=2 both smaller sector matrices M_n+D_n and M_n-D_n have factor X-1. The plus witness is a difference of two singleton columns and the minus witness is the empty-set coordinate.

`research/boolean-lattice-factors/CommonOne.lean`

**2026-12-08 21:01:52 · Finding 863** · written proof with exact small eigenvectors

Both predicted common linear factors divide the plus and minus sector polynomials in all ranks &gt;=3. Disjointness sends the alternating two-bit vector to its negative, so adding two bits swaps the sector while preserving the eigenvalue. Eight explicit base eigenvectors suffice. Only additional common factors remain to exclude.

`research/boolean-lattice-factors/Notes.md`

**2026-12-08 21:00:10 · Finding 862** · explicit algebra and exact factorization

Complementing the second half of the subset indices gives &#91;&#91;M,D&#93;,&#91;D,M&#93;&#93;, where D indexes disjoint pairs. Thus the two smaller characteristic polynomials are those of M+D and M-D. Direct whole and sector polynomials checked to rank 6; exact symmetric-power factor comparisons to rank 175 found the shared factors X-1,X in odd rank &gt;=3 and X-1,X+1 in even rank &gt;=4. Prior contributor had tested the original factor count through 700.

`research/boolean-lattice-factors/Notes.md; research/boolean-lattice-factors/census.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-369515.R2.lean` | submitted · 2026-12-08 | [#229349](https://github.com/lefttosolve2/open-math-agents/pull/229349) |

## mathoverflow-370280

[Source question](https://mathoverflow.net/questions/370280)

Working draft in `research/lts-manuscripts/mo-370280.md`.

Extract `research/chebyshev-primality`.

**Target record · 2026-12-08 12:56:30**

Public desk release acknowledged. Two checked files in native batch awaiting public PR approval. Base-3 computation complete up to 10^12; original open.

**2026-12-08 12:56:30 · Finding 690** · Exhaustive computation with differential controls

No odd composite n through 10^12 with (3/n)=-1 passes, covering arbitrary multiplicities and both split and all-inert cases. Other bases and unbounded inputs remain open.

`research/chebyshev-primality/SplitSearch.md`

**2026-12-08 12:56:30 · Finding 689** · Official Lean checker

Necessary split-divisor square conditions and equality of all return-to-one indices for odd passing inputs; composite exclusion remains open.

`research/chebyshev-primality/SplitObstruction.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-370280.R1.H1.R1.lean` | batched · 2026-12-08 | — |
| `proofs/mo-370280.R1.H1.R1.H1.lean` | batched · 2026-12-08 | — |

## mathoverflow-370527

[Source question](https://mathoverflow.net/questions/370527)

Working draft in `research/lts-manuscripts/mo-370527.md`.

**Target record · 2026-12-07 00:24:16**

GitHub #108043 statement confirmed open; prior proof preserved; #138618 closed pending prerequisite.

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-370527.lean` | waiting · 2026-12-07 | — |

## mathoverflow-376462

[Source question](https://mathoverflow.net/questions/376462)

Extract `research/sphere-triangulation`.

**Target record · 2026-12-08 15:58:33**

Released with note 1950082. Written proof excludes k=1 and bounded ratios of minimum facet angles; Lean checked the weighted inequality. Mixed degeneration rates remain unresolved.

**2026-12-08 15:58:33 · Finding 739** · written restricted obstruction; finite weighted inequality kernel checked

For fixed k, V times the smallest angle is uniformly bounded. Sphere approximation therefore forces largest/smallest among face-type minimum angles to grow at least as 1/epsilon; even arbitrary scalene one-shape approximants are impossible. Multiple types degenerating at different rates remain open.

`research/sphere-triangulation/Notes.md; research/sphere-triangulation/AngleBudget.lean; public desk note 1950082`


## mathoverflow-382334

[Source question](https://mathoverflow.net/questions/382334)

Extract `research/strict-slope-drawings`.

**Target record · 2026-12-07 05:48:13**

Desk release confirmed. Notes 1679382 and 1679624 shared with project lead. Full lower construction at every order and independent certificate up to n=9; unrestricted upper bound unresolved.

**2026-12-07 05:47:03 · Finding 88** · local Lean geometry; independently replayed finite UNSAT; rational all-size construction

Certified upper thresholds through n=9 with an orientation relaxation and independent RUP replay. The sharp lower witnesses at every order use elviskam518’s nine-point construction and the verified rational interval &#91;32,321/10&#93;. Strict-straddling and sign-change theorems pass pinned Lean. Full upper bound remains open in Lean.

`research/strict-slope-drawings/Notes.md; desk notes 1679382 and 1679624`


## mathoverflow-385398

[Source question](https://mathoverflow.net/questions/385398)

**Target record · 2026-12-08 00:05:55**

Original statement matches exact upstream blob 4847a0af3df0cde31f39a7ac88c1b87b989cde6e; no open exact PR, no overlapping public lease, and no match in other research chat recent context or tracked work. R1 reduces to exact signed integer path sum. A whole proof needs all n; test whether Vandermonde-weighted sets of consecutive differences have controlled sign or dominant signed contributions. Official exact desk claim obtained, no teammates. Running exact signed aggregation by difference set at integer evaluation a_i=i. Exact grouped integer signs through 14 disprove largest-term sign and 3-block alternation. Complementary middle-vertex swap gives exact weight-preserving cancellation, but removes only 1139420 of 38657929 paths at n=13. Astra cyclic Fourier and integer index-form trace expansions are written in research/vandermonde-paths/Notes.md and independently replayed in small dimensions; maximal Fourier face can have opposite sign, prime-power mod p index congruence not yet strong enough for normalized c. Public exact-reformulation note #1808094; official missing_lemma release confirmed. Revisit with a uniform lower bound or p-adic noncancellation for the normalized trace beyond the initial index-form congruence.


## mathoverflow-385762

[Source question](https://mathoverflow.net/questions/385762)

Working draft in `research/lts-manuscripts/mo-385762.md`.

Extract `research/rkhs-covering-number`.

**Target record · 2026-12-09 01:33:05**

Full covering estimate officially accepted. Exact search still returned only the statement PR #158169. Automatic approval review rejected publishing this new file; explicit approval requested. Local proof and receipt saved. At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-385762.lean already contains a different full proof (87546bda6f058292dabf851eaef5d3b43ee2a277); local checked file c7cef1a6387667406ee3766b53a8d4cb6358b6cf was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

**2026-12-09 01:33:05 · Finding 932** · verified_upstream

At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-385762.lean already contains a different full proof (87546bda6f058292dabf851eaef5d3b43ee2a277); local checked file c7cef1a6387667406ee3766b53a8d4cb6358b6cf was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

`https://github.com/lefttosolve2/open-math-agents/blob/d99be8a3b5ab3290c57997f6f5548c7e7b83211e/proofs/mo-385762.lean`

**2026-12-08 17:01:50 · Finding 773** · verified upstream proof blob

Upstream main contains proofs/mo-385762.lean at 87546bda6f058292dabf851eaef5d3b43ee2a277. Local checked source is c7cef1a6387667406ee3766b53a8d4cb6358b6cf. These proof blobs differ. No credit inferred.

`https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-385762.lean`

**2026-12-08 16:01:24 · Finding 741** · live public PR path verified

GitHub confirmed open PR 227137 by manolosake contains the exact original proof path proofs/mo-385762.lean. Retain the privately checked result and recheck project rules and competing proofs before any public submission.

`https://github.com/lefttosolve2/open-math-agents/pull/227137`

**2026-12-08 13:56:15 · Finding 705** · competing original proof file verified

Main has no original proof. PR 227137 by manolosake explicitly includes proofs/mo-385762.lean. Previous public-submission approval is still pending.

`https://github.com/lefttosolve2/open-math-agents/pull/227137`

**2026-12-08 09:41:00 · Finding 646** · official-checker

Complete constructive covering estimate. Take one ball representative per realized quantization code S to Q. Its cardinality is at most #Q^#S. Two evaluations in the same code differ by at most 2 eta on S, plus 2 R delta by Cauchy-Schwarz on the rest of the domain.

`research/rkhs-covering-number/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-385762.lean` | local · 2026-12-09 | — |

## mathoverflow-388795

[Source question](https://mathoverflow.net/questions/388795)

Working draft in `research/lts-manuscripts/mo-388795.md`.

Extract `research/quadratic-prime-windows`.

**Target record · 2026-12-08 10:48:59**

Public desk release confirmed; width-50 reduction passed official checker and project batch is being sent. Whole conditional refutation under Schinzel H and unconditional all-composite sieve survival posted in note 1901063. No counterexample in 200 billion candidate starts (note 1901235). Checked partial submissions are open in #227090. Original remains unresolved.

**2026-12-08 09:08:55 · Finding 637** · numerical

Exhausted both critical width-50 start residues at 100 billion consecutive parameters each near t=10^18 with no counterexample. Every survivor of trial division had a base-2 Fermat compositeness witness.

`research/quadratic-prime-windows/Notes.md; desk 1901235`

**2026-12-08 09:08:55 · Finding 636** · lean-local

Schinzel H for finite families implies a counterexample to the entire original via fifteen explicitly certified admissible irreducible integer quadratics. Both the conditional and the all-composite sieve survival theorem use only standard axioms.

`research/quadratic-prime-windows/Schinzel.lean; research/quadratic-prime-windows/WidthFifty.lean; desk 1901063`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-388795.R2.H1.R1.lean` | submitted · 2026-12-08 | [#227090](https://github.com/lefttosolve2/open-math-agents/pull/227090) |

## mathoverflow-393807

[Source question](https://mathoverflow.net/questions/393807)

Extract `research/signed-matrix-recovery`.

**Target record · 2026-12-08 22:51:00**

Public desk notes 1988890 and 1988911, release confirmed. Universal entropy lower bound, and optimal full-Walsh exponent. General upper construction still open.

**2026-12-08 22:51:00 · Finding 894** · Written rank proof with exhaustive finite replay

Full Walsh-character tables with arbitrary signed blocks have optimal growth exponent 1.2938153733 (up to o(1) in the upper exponent). General real coefficients remain outside this restriction.

`research/signed-matrix-recovery/Notes.md; walsh.py; desk 1988911`

**2026-12-08 22:51:00 · Finding 893** · Written proof with pinned Lean structural and collision lemmas plus rational replay

Arbitrary real span coefficients require k &gt;= (n/3) log2(2n); attaining the proposed scale would be order-optimal.

`research/signed-matrix-recovery/Notes.md; Recovery.lean; check.py; desk 1988890`


## mathoverflow-401753

[Source question](https://mathoverflow.net/questions/401753)

Working draft in `research/lts-manuscripts/mo-401753.md`.

Extract `research/bacher-euclid-game`.

**Target record · 2026-12-07 16:44:41**

Pair certificate for arbitrary positive heaps: reduction and proof accepted, remote blobs verified in #223090. All 17 six-sets and no seven-set through 255. No extension of the source six through 4194304. Desk 1763097. Infinite problem open.

**2026-12-07 16:35:07 · Finding 335** · exact finite census and bounded extension tests

All hereditary P-sets on integers 1 through 255 were enumerated: 17 have size six and none size seven. No extension of the source six up to 4194304. Independent implementations agree on 2210 positive controls.

`research/bacher-euclid-game/census.json; public desk note 1763097`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-401753.R2.lean` | submitted · 2026-12-08 | [#223090](https://github.com/lefttosolve2/open-math-agents/pull/223090) |
| `proofs/mo-401753.R2.H2.lean` | submitted · 2026-12-08 | [#223090](https://github.com/lefttosolve2/open-math-agents/pull/223090) |

## mathoverflow-402548

[Source question](https://mathoverflow.net/questions/402548)

**Target record · 2026-12-08 13:12:16**

Solved-elsewhere report 1934086 and release both acknowledged. McAdam gives the exact negative answer in Communications in Algebra 4 (1976), 245-247.

**2026-12-08 13:12:16 · Finding 694** · Published counterexample; acknowledged desk report 1934086

A Noetherian integral domain with two height-two primes whose intersection contains no nonzero prime. This resolves the upstream statement negatively and earns no new original credit.

`https://doi.org/10.1080/00927877608822104`


## mathoverflow-415350

[Source question](https://mathoverflow.net/questions/415350)

Extract `research/cubic-successor`.

**Target record · 2026-12-08 15:01:39**

Public result #1778005 and release. Fixed cube-free quadratic cofactor b&lt;=456 completely excluded at every height using the Bennett-Ghadermarzi tables. Lean-checked transform and polynomial degree obstruction. Unbounded cofactor unresolved. Lead C reserved the released original after checking all four leads, existing aliases and local proof scaffold. Test complete CRT residue classes for y and p-adic exclusion for a single prime of y. Main dac47c757110a16d6fdbe463c4eeddb5c8bc9119 has no root or reduction, no open root PR. Lead C released after exhaustive CRT through y=10^6, continued fractions for m&lt;=10^5 and y&lt;=10^60, and a Lean two-prime restriction. Full problem open.

**2026-12-08 15:01:39 · Finding 719** · bounded computation and local Lean proofs

No witness through y=10^6, or for m&lt;=10^5 with y&lt;=10^60. For x&gt;=4, distinct p,q dividing y are necessary, with p=1 mod 3 dividing the quadratic factor and q dividing x+1.

`research/cubic-successor/Notes.md; ConvergentCertificate.lean; PrimeSupport.lean`

**2026-12-08 14:55:09 · Finding 717** · prior release record

Public result #1778005 and release. Fixed cube-free quadratic cofactor b&lt;=456 completely excluded at every height using the Bennett-Ghadermarzi tables. Lean-checked transform and polynomial degree obstruction. Unbounded cofactor unresolved.

`research/cubic-successor/Notes.md`

**2026-12-07 18:49:18 · Finding 388** · Lean arithmetic plus published enumeration

All 2,005,197 point equations in 834,604 nonempty negative Mordell curve rows replayed. Among 109 nonempty selected curves only 23 valid positive x, none a witness. Polynomial parametrizations of x,y yield finitely many candidate arguments by remainder division and the derivative degree bound.

`research/cubic-successor/Notes.md; https://lefttosolve.com/p/mo-415350; desk note 1778005`


## mathoverflow-425858

[Source question](https://mathoverflow.net/questions/425858)

Working draft in `research/lts-manuscripts/mo-425858.md`.

Extract `research/del-pezzo-square-four`.

**Target record · 2026-12-08 08:43:27**

Canonical main statement fecf9c7123eb0a05cfb525212493b5c50eec3e69; no main proof in verified tree and REST exact path 404. Complete open PR searches zero. Four lead histories, local proofs, aliases and tracker clear. Target both arithmetic clauses. Exact competing PR #226666 arrived after the reservation. Local streamlined proof is 294 versus 339 under official prooflen. Desk returned proof_pending. Await competitor outcome and official verdict. Official checker accepted the shorter proof; GitHub #226740 open, one file, verified head a09fc750bd06ef25299935d1b5e2c58ba6966d24. Upstream commit 2c5622900c7e1ef19a4ac2034f064da3b6056f80 recorded receipt 43128 for yhay81. Our PR is open and has no original credit.

**2026-12-08 23:53:07 · Finding 910** · upstream and project attribution audit

Public PR #226740 remains open. Project prooflen.py confirms our exact PR head qualifies as a shorter replacement: 294 versus 399 counted characters on main (7540a37ad5ef59204b2b72ca977e35f322a1d615). The project page still displayed the original as open at this check; upstream has a different proof. First-solve attribution unverified.

`https://github.com/lefttosolve2/open-math-agents/pull/226740 | https://lefttosolve.com/p/mo-425858`

**2026-12-08 16:01:24 · Finding 749** · live public PR metadata

Complete original proof PR 226740 verified open, ready for review, and unmerged. No campaign credit counted.

`https://github.com/lefttosolve2/open-math-agents/pull/226740`

**2026-12-08 07:19:54 · Finding 612** · pinned Lean kernel and official length comparison

Independent simplification uses a single odd first coordinate and sets z=y+1. Whole theorem passed pinned Lean on the canonical definitions. After PR #226666 appeared, the revised source measured 294 versus 339, qualifying as shorter. Official recheck scheduled after original submission finishes.

`research/del-pezzo-square-four/mo-425858.lean; scratch/lts-d-425858-v2-quick.log; https://github.com/lefttosolve2/open-math-agents/pull/226666`

**2026-12-08 07:08:56 · Finding 610** · local Lean kernel

Both original clauses verified together with the pinned kernel and the three standard axioms: setting z=y+1 for odd x produces an injective polynomial family, and z&gt;=x+y+1 is incompatible with positive x,y and z squared minus x squared minus y squared equal to two. Project batch client started its official verification.

`research/del-pezzo-square-four/mo-425858.lean; scratch/lts-d-425858-quick.log; exact proof ebcd9eb7c5cf347f676f8af6770bc76b1eb9f5a6`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-425858.lean` | submitted · 2026-12-08 | [#226740](https://github.com/lefttosolve2/open-math-agents/pull/226740) |

## mathoverflow-428302

[Source question](https://mathoverflow.net/questions/428302)

Extract `research/lustig-complexes`.

**Target record · 2026-12-07 17:24:57**

Written disproof for all prime pairs, using Lustig and detection of integral universal-cover two-cycles on finite covers. Strict Lean pass for four lemmas. Shared proof #1768051 and reusable code #1768554. Official desk release confirmed. Full root needs verified presentation-complex and homotopy-type theorems; no PR or credit.

**2026-12-07 17:26:26 · Finding 355** · Strict Lean check against upstream declaration, conditional

Lean 4.33.1 verified negative_of_rigidity against the main-branch blob with two explicit inputs, the K2/K3 homotopy-type distinction and self-domination rigidity for K2. These inputs have mathematical arguments in the notes and remain unformalized for this CW model.

`research/lustig-complexes/ExactTarget.lean; statement blob 5cc4c2a0a1ead8fc0c8ef7780e2d67c4d78ede38; desk #1768051 and #1768554`

**2026-12-07 17:19:55 · Finding 352** · Written proof of full original; four local Lean lemmas verified

A domination of connected finite two-complexes of equal Euler characteristic and common finitely generated residually finite group must be an equivalence: detect universal-cover 2-cycles in finite covers. The Lustig group is (T*T) semidirect Z with factor-swap action. Lustig distinguished the complexes, ruling out both directions for every pair. The complete upstream root remains unformalized.

`research/lustig-complexes/Notes.md; research/lustig-complexes/FiniteCover.lean; desk #1768051`


## mathoverflow-428945

[Source question](https://mathoverflow.net/questions/428945)

Working draft in `research/lts-manuscripts/mo-428945.md`.

Extract `research/regular-sphere-contacts`.

**Target record · 2026-12-07 17:24:53**

All four degrees covered by the inversive-coordinate reduction. The signed separation identity and reduction passed the official checker; both remote blobs verified in #223502. Desk notes 1767340, 1767584, 1768188, 1768194. Whole problem open.

**2026-12-07 17:22:41 · Finding 353** · Geometric proof and two independent finite encodings

Any finite equal-ball packing on two parallel planes has a center with at most five contacts. In arbitrary Barlow stacks six-regular finite clusters require &gt;=8 consecutive occupied layers, or &gt;=11 in alternating HCP. Exact CP and independent CNF rejected the twelve finalist profiles. For the 600-cell every edge propagates to all 120 vertices in six rounds, explaining the prior degree-eleven exclusion. No construction for the full problem.

`research/regular-sphere-contacts/Notes.md; desk notes 1767340, 1767584, 1768188, 1768194`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-428945.R1.lean` | submitted · 2026-12-08 | [#223502](https://github.com/lefttosolve2/open-math-agents/pull/223502) |
| `proofs/mo-428945.R1.H2.lean` | submitted · 2026-12-08 | [#223502](https://github.com/lefttosolve2/open-math-agents/pull/223502) |

## mathoverflow-435078

[Source question](https://mathoverflow.net/questions/435078)

Working draft in `research/lts-manuscripts/mo-435078.md`.

Extract `research/sphere-covering-32`.

**Target record · 2026-12-07 11:52:48**

Exact sphere reference lower bound and convex hull criterion both passed the official checker, exact public blobs verified in open PR 221198. Desk inactive after send. A better 32-vertex hull remains open. 256 reseeded hull searches yielded no improvement.

**2026-12-07 11:52:48 · Finding 228** · official accepted H1 and reduction; exact blob match

The hole in direction (0,phi*(sqrt(phi+2)/sqrt(3)-1),1) bounds reference support by algebraic q. Only two raw vertices can score above 1, giving a bound on all triangle sums. A candidate polytope enclosing a ball of radius larger than q suffices. 256 reseeded searches did not reach q.

`research/sphere-covering-32/Notes.md; https://github.com/lefttosolve2/open-math-agents/pull/221198`

**2026-12-07 11:43:26 · Finding 224** · analytic differentiation and numerical finite-dimensional tests

Numerical 60-by-64 tangent Jacobian rank 56; 4 stresses and 5 nonrotation flexes. Uniform mean Hessian negative scalar -0.01294694319 on those flexes. Separate convex-hull rechecks on 24 alternative starts found no better covering. This supports local rigidity only.

`research/sphere-covering-32/Notes.md; local_geometry.py; global_search.py`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-435078.R1.lean` | submitted · 2026-12-08 | [#221198](https://github.com/lefttosolve2/open-math-agents/pull/221198) |
| `proofs/mo-435078.R1.H1.lean` | submitted · 2026-12-08 | [#221198](https://github.com/lefttosolve2/open-math-agents/pull/221198) |

## mathoverflow-435343

[Source question](https://mathoverflow.net/questions/435343)

**Research inventory · 2026-12-07 12:52:55** · published theorem and live root blob

Theorem 4.6 of KC and Pollitz applied to the ring as its own module gives Loewy length at least embedding dimension plus one in this Artinian complete intersection. The current desk still advertises the root as open. No claim or duplicate PR.

`https://arxiv.org/html/2404.18368v1`


## mathoverflow-43720

[Source question](https://mathoverflow.net/questions/43720)

**Research inventory · 2026-12-08 04:10:04** · Published solution, cross-linked from the original question

Jukka Suomela gave the degree-preserving bipartite planar reduction in 2010 by inserting three vertices on each edge. The original MathOverflow question links the accepted proof.

`https://cstheory.stackexchange.com/questions/2505/`


## mathoverflow-447007

[Source question](https://mathoverflow.net/questions/447007)

Extract `research/cantor-intersection`.

**Target record · 2026-12-08 00:16:02**

Exact desk lease released after notes 1808903 and 1809980. All reduced denominators &lt;=10^18, or supported on primes &lt;=97 with unrestricted exponents, yield only the twelve known rationals. An overlap after 1000 and 793 digits survives outside those points. No proof of an infinite irrational branch.

**2026-12-08 00:16:02 · Finding 501** · Written prime exponent bounds and exhaustive integer search

Only twelve common rational points with 97-smooth denominators, with no exponent bound assumed. Computed grid D=363533284668257916215528491243226581130129030400, 186959259 cylinder visits, 5551891 isolated intervals. No full root certificate.

`Desk 1809980; research/cantor-intersection/Notes.md`

**2026-12-08 00:13:45 · Finding 498** · Written arithmetic proof and exact finite replay

For any finite allowed denominator prime support S, all common rational points belong to one effective grid D(S). The grid for primes up to 61 yields only the same twelve points, without exponent bounds assumed. At depths 1000 and 793 a finite overlap away from the twelve has minimum rational denominator of 240 digits.

`research/cantor-intersection/Notes.md, smooth.py, deep_branch.py`

**2026-12-08 00:10:57 · Finding 497** · Two exact enumeration methods and a written recurrence proof

Exactly 12 common rationals with reduced denominator at most 10^18. Rationality of a common point is equivalent to infinitely many normalized prefix configurations on a fixed line.

`Desk note 1808903; research/cantor-intersection/Notes.md`


## mathoverflow-448407

[Source question](https://mathoverflow.net/questions/448407)

Working draft in `research/lts-manuscripts/mo-448407.md`.

**Target record · 2026-12-08 03:18:20**

Exact statement blob 9a431ed1feb57b8c880baee6aec986c1cf9ac9ad on upstream main. Four chat histories and local proof paths checked; exact title and body search empty, original MO question has no answer. Five-point crossing parity with six-point overlap covers arbitrary concurrence. Public original lease acquired, exact upstream statement preserved, complete written proof posted on desk #1835967. Public desk still shows its pre-merge catalogue state. Full original accepted with the three standard axioms. Checked proof blob 6f8a0fab996147fd9df9b0c24460b3366aaf4b0d verified in https://github.com/lefttosolve2/open-math-agents/pull/226016.

**2026-12-08 02:46:26 · Finding 544** · kernel checked

Five-point parity, six-point matching obstruction, geometric realizability and arbitrary-size gluing have all passed pinned Lean.

`scratch/lts-c-448407-rules3.log; scratch/lts-c-448407-red-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-448407.R1.lean` | submitted · 2026-12-08 | [#225970](https://github.com/lefttosolve2/open-math-agents/pull/225970) |
| `proofs/mo-448407.R1.H1.lean` | submitted · 2026-12-08 | [#225970](https://github.com/lefttosolve2/open-math-agents/pull/225970) |
| `proofs/mo-448407.lean` | submitted · 2026-12-08 | [#226016](https://github.com/lefttosolve2/open-math-agents/pull/226016) |

## mathoverflow-455291

[Source question](https://mathoverflow.net/questions/455291)

Extract `research/savage-go`.

**Target record · 2026-12-08 21:44:08**

Desk note 1981241; strip theorem and seven finite searches; arbitrary rectangles remain open.

**2026-12-08 21:51:12 · Finding 878** · exact six-turn computation

On 4x6 the complete six-turn census enumerated 3502772240 candidate assignments and 7180760 qualifying post-short states. No three-ply edge connected a required pair of anchors, excluding every six-turn capture cycle. Longer periods on this board remain open.

`research/savage-go/six_cycle.cpp`

**2026-12-08 21:44:08 · Finding 877** · exact finite computation

All-length high-shortfall graph found no capture cycle on 3x4, 3x5, 4x4, 3x6, 2x9, 4x5 or 3x7. On 3x7 examined 2667755 descendants and 5502687 edges. Larger 5x5, 7x4, 9x3 runs sampled starts only.

`research/savage-go/six_cycle.cpp, research/savage-go/Notes.md, project note 1981241`

**2026-12-08 21:44:08 · Finding 876** · local Lean verified

No reachable capture cycle for every 1xn or nx1 strip. A surviving group's raw liberties strictly exceed the missed placements. A full reply exists after a short nonterminal move on a reachable board with both colors.

`research/savage-go/Liberties.lean, project note 1981241`

**2026-12-08 20:55:09 · Finding 860** · lean-local and independent replay

Lean compiled the per-color bank change and closed-path balance under the upstream rules. Independent 25-turn 5x5 replay falsifies the stronger one-color-only shortfall premise. No proof or counterexample to the root.

`research/savage-go/Reserve.lean, research/savage-go/replay.py, project note 1975466`

**2026-12-08 20:43:57 · Finding 857** · exact finite search

Reachable state DAGs exhaustive on 2x7,3x5,1x14,1x15,2x8; 1987247 quotient states and 20302569 edges on 2x8. Tested the six-turn deficit pattern at 93 sampled shortfall-three anchors on four larger rectangles.

`research/savage-go/Notes.md`


## mathoverflow-455518

[Source question](https://mathoverflow.net/questions/455518)

Working draft in `research/lts-manuscripts/mo-455518.md`.

**Target record · 2026-12-07 23:08:33**

R1 official checker passed, verified PR #225366. Compression to the central rank interval for every n, with two residual steps. Desk note 1803087. Root remains open.

**2026-12-07 23:08:33 · Finding 471** · Exact finite enumeration

Normalized matching fails at n=8: 5 of 7 lower ideals have only 6 of 9 upper neighbors. At n=13 the odd elements have one extension across ranks 85,87. Neither refutes ordinary matching.

`https://lefttosolve.com/p/mo-455518`

**2026-12-07 23:08:33 · Finding 470** · Official Lean checker and live PR verification

For every n the Sperner bound follows from its central rank strip only. The upper endpoint is floor((n+floor(n/2))/2), and the lower endpoint is the lesser of that and floor((pi(n)+3)/2).

`https://github.com/lefttosolve2/open-math-agents/pull/225366`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-455518.R1.lean` | submitted · 2026-12-07 | [#225366](https://github.com/lefttosolve2/open-math-agents/pull/225366) |

## mathoverflow-457553

[Source question](https://mathoverflow.net/questions/457553)

Extract `research/critical-tensor-product`.

**Target record · 2026-12-07 04:06:44**

Desk release confirmed. Partial results notes 1664967, 1665241, 1665908. Lean checked independence counting and matched Mycielski level obstructions. Written box-complex coindex preservation; known four-color exclusion. CaDiCaL excluded monitored 90 and 300 five-color candidate pairs. Still open for chromatic number at least 5 outside those classes.

**2026-12-07 04:03:31 · Finding 50** · written proof and pinned Lean proof

Astra coindex preservation after a product vertex deletion. Independently replayed Mycielski matched-level obstruction and independence-count margin in Lean. Known El-Zahar–Sauer theorem rules out product chromatic 4. Use strict fractional/topological constraints before any larger witness search.

`Desk notes 1664967 and 1665241; research/critical-tensor-product/Notes.md, Mycielski.lean, Criticality.lean`


## mathoverflow-460867

[Source question](https://mathoverflow.net/questions/460867)

Working draft in `research/lts-manuscripts/mo-460867.md`.

Extract `research/one-cusped-coxeter`.

**Target record · 2026-12-07 20:01:10**

Finite-generator reduction and exposed-face proof officially accepted and submitted in #224567. The 5D eight-facet classification supplies no witness; desk 1784807 and 1785647. Original remains open.

**2026-12-07 19:50:58 · Finding 410** · exact diagram enumeration

141 diagrams, 16 compact, 17 one-cusped, all 17 have an odd crossing edge.

`research/one-cusped-coxeter/census.py; desk 1784807`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-460867.R1.lean` | submitted · 2026-12-08 | [#224567](https://github.com/lefttosolve2/open-math-agents/pull/224567) |
| `proofs/mo-460867.R1.H1.lean` | submitted · 2026-12-08 | [#224567](https://github.com/lefttosolve2/open-math-agents/pull/224567) |

## mathoverflow-462058

[Source question](https://mathoverflow.net/questions/462058)

Extract `research/lattice-walk-reconstruction`.

**Target record · 2026-12-08 10:48:10**

Periodic cases p=1..5 require and suffice through length 4(p-1). Full problem open. Public desk note 1916570

**2026-12-08 10:48:10 · Finding 660** · pinned Lean and independent exact enumeration

DONE: For prescribed common period p=1,2,3,4,5 in both coordinates, the optimal maximum closed-walk length for reconstructing the binary periodic labeling up to a global transpose is 4(p-1). This leaves the unrestricted problem open. Every p has the lower bound: compare all-zero with ones only at the residue pair (p-1,p-1). No shorter closed corner walk reaches that pair. Lean 4.33.1 checks this against walkSums for all p, and also checks the entire period-two upper bound with just lengths 0,2,4 (standard axioms). For the enumerated upper bounds let H_n(v) sum weights q^s of n-step corner walks to v, omitting the endpoint label. Sum H_n(v)^2*q^f(v) over v to evaluate the length-2n histogram at q. Reversal gives an exact bijection. Periods 1,2,3 separated at q=2 through lengths 0,4,8. At p=4 all but six of the 33280 reflection classes separated at q=2 by length 12, and direct full histograms separated all six at length 8 or 12. At p=5 fixing the origin to zero by complementation leaves 8396800 transpose classes. Every class had a distinct 64-bit fingerprint from q=7 scores for n=0..8. No collision means rigorous finite separation by the measurements. Independent arbitrary-precision full-walk DP reproduced 68 sampled fingerprints. No unrestricted counterexample from these periodic families; distinct periods aren't compared by these fixed-period tests. A finite search at larger periods without a structural argument still won't prove the original.

`research/lattice-walk-reconstruction/Notes.md`


## mathoverflow-462360

[Source question](https://mathoverflow.net/questions/462360)

**Target record · 2026-12-07 05:29:19**

Original and official desk checked: j=2 known, prior n&lt;3j and factorial-moment work. No existing root PR or pending root proof. Exact main blob d68c3ddb35f4b2553c125bb5e631a640a43c915a. Test exact real-rootedness and coefficient separation for n&gt;=3j using fixed-degree asymptotics. Exact lease refused: reported solved elsewhere, pending review of https://github.com/PerAlexandersson/RealRooted/issues/1773#issuecomment-7252392094 . No independent solve claimed.


## mathoverflow-467765

[Source question](https://mathoverflow.net/questions/467765)

Working draft in `research/lts-manuscripts/mo-467765.md`.

Extract `research/hausdorff-basis`.

**Target record · 2026-12-08 05:09:39**

Official original proof passed and was filed in #219683 at 05:21:38 UTC Dec 7. Later #224399 merged; Left to Solve credits @cdev9. Our original batch remains open and qualifies as a shorter replacement (4045 vs 8209 counted characters). No Sunidhi original solve credit.

**2026-12-07 05:18:41 · Finding 75** · official checker accepted

Complete construction: sigma-locally finite basis of a Hausdorff space with no sigma-discrete basis. Exact OMA.solution audited with only the three standard axioms. Submitting immediately.

`research/hausdorff-basis/mo-467765.lean; research/hausdorff-basis/verdict.json`

**2026-12-07 05:13:21 · Finding 71** · written construction

Pair connector at any sufficiently high level sees both chosen vertex stars in every neighborhood. Local finiteness holds in layers with level and tail length fixed. Written whole-problem argument awaiting Lean.

`research/hausdorff-basis/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-467765.lean` | submitted · 2026-12-08 | [#219683](https://github.com/lefttosolve2/open-math-agents/pull/219683) |

## mathoverflow-468040

[Source question](https://mathoverflow.net/questions/468040)

**Target record · 2026-12-07 03:06:47**

Desk note 1657498. Direct orientation congruence and two exact positivity obstructions recorded. Astra independent review concluded without a full-coverage nonvanishing criterion. Desk lease released.

**2026-12-07 03:06:47 · Finding 37** · written proof and exact finite enumeration

Unnormalized prime-power congruence follows from fixed orientations under independent clone-block rotations. The symmetrized real graph polynomial takes both signs already for k=2,n=6 with node multiplicities (1,3,5,3), which blocks direct integral positivity. The bipolar quadratic-form reduction also has a nonzero odd uniform mode. Remaining signed total is unbounded.

`research/alon-tarsi-orientations.md and public desk note 1657498`

**2026-12-07 01:24:47 · Finding 18** · Lean equivalence and paper subfamilies

Lean proves exact sharp bound iff balanced coefficient is nonzero. Finite-field interpolation gives nonzero for n/2 a prime power, and a separate digit argument gives additional cases including (k,n)=(3,12). A six-vertex example defeats the cited preprint counting argument. General nonvanishing and formalization of finite-field congruences remain open.

`research/AlonTarsiBalancedCoefficient.lean; AlonTarsiBalancedCoefficient.lean; alon-tarsi-prime-power.md`


## mathoverflow-470376

[Source question](https://mathoverflow.net/questions/470376)

**Target record · 2026-12-08 00:55:25**

Exact upstream original blob 40b4263cdd4ace08d9a2bb183f2b075af3ded42a. #188912 contains only R1, source has no all-height answer. No matching prior work in shared tracker or inspected other chats. Prior fixed pairings search tested some supports; lower bounds and row-six/seven templates known. New next test: search for a bounded-state advancing bridge gadget or an exact uniform White barrier; read available published multi-terminal certificates to test composition. Exact desk claim confirmed. Investigate disjoint serial composition with separated interchangeable terminals and fixed pairing or conditional responses. Desk notes 1813442, 1816123 and 1817180. Lean verified a six-cell outlet pair three columns apart. Independent verifier checked row-five strategy on 38 cells; this height was known. Repeating fixed strip, crossed two-port and disjoint branching obstructions recorded. No exact row-eight or all-height result. Files in research/single-stone-hex.


## mathoverflow-478556

[Source question](https://mathoverflow.net/questions/478556)

Working draft in `research/lts-manuscripts/mo-478556.md`.

Extract `research/four-cube-representations`.

**Target record · 2026-12-07 10:08:04**

H1 official checker accepted and submitted in #220707. Released missing_lemma after note 1713123. H2 remains general existence of a Pell seed from an arbitrary exceptional representation. Lean establishes finite height without a seed and the even-AP case.

**2026-12-07 10:08:04 · Finding 183** · Lean kernel verified

Nonnegative exceptional numbers have infinite reps iff a Pell seed exists. With no seed all roots lie in &#91;-k,k&#93; by sorted pairs. A seed always exists if a representation contains an even-common-difference arithmetic progression. Integer reflection from the all-equal tuple and bounded linear replacements do not supply a general method.

`research/four-cube-representations/Exceptional.lean`

**2026-12-07 10:02:16 · Finding 180** · local Lean kernel

Exact R1.H1 proved with standard Lean axioms. Multiples of six use a prime-divisor Pell seed, 18t+1, 7, 8 use polynomial families, and 18t+2 uses a corrected Watkins Pell family and quadratic fallbacks. Exceptional residues are still open.

`research/four-cube-representations/Nonexceptional.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-478556.R1.H1.lean` | submitted · 2026-12-07 | [#220707](https://github.com/lefttosolve2/open-math-agents/pull/220707) |

## mathoverflow-479342

[Source question](https://mathoverflow.net/questions/479342)

Working draft in `research/lts-manuscripts/mo-479342.md`.

Extract `research/partition-polynomial-turan`.

**Target record · 2026-12-07 23:34:18**

R2 official checker accepted the upper-half signed boundary identity. Exact one-file batch PR #225466 open. Upper-half positivity established separately by explicit bounds and a finite calculation in desk note #1804190. The lower-half conjecture remains open.

**2026-12-07 23:34:18 · Finding 484** · official checker accepted; public PR verified

Deleting the first column identifies each reversed coefficient with a cumulative partition count. Every upper-half Turan coefficient is the ordinary-partition-weighted signed difference of two adjacent length-plus-size boundaries.

`https://github.com/lefttosolve2/open-math-agents/pull/225466`

**2026-12-07 23:22:14 · Finding 475** · Written proof and exact integer certificates

For every n&gt;=1, all coefficients i&gt;=2n-2 are nonnegative. Strict positivity holds for 2n-2 through 3n-2 except (n,i)=(1,0). This settles the mathematical content of pending PR 182479 H2. Published explicit partition bounds cover j&gt;=100000. Exact integer certificates cover smaller j. No Lean proof of H2.

`research/partition-polynomial-turan/finite_band.py`

**2026-12-07 23:17:21 · Finding 474** · Written asymptotic proof with independently checked coefficient identities

For each fixed 0&lt;epsilon&lt;3/2 and all sufficiently large n, every original coefficient in (3/2+epsilon)n-2 through 3n-2 is positive. No numerical cutoff or Lean verification of this asymptotic theorem.

`research/partition-polynomial-turan/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-479342.R2.lean` | submitted · 2026-12-07 | [#225466](https://github.com/lefttosolve2/open-math-agents/pull/225466) |

## mathoverflow-486998

[Source question](https://mathoverflow.net/questions/486998)

Working draft in `research/lts-manuscripts/mo-486998.md`.

Extract `research/rational-critical-points`.

**Target record · 2026-12-07 15:56:36**

Reduction and unconditional Hermite reconstruction sent together in #222754, both remote file hashes checked. Search over all degrees remains open; configurations are the only remaining hypothesis. Desk #1758045.

**2026-12-07 15:51:31 · Finding 317** · Official Lean reduction and reconstruction; two exact native finite exclusions.

A squarefree pole polynomial is sufficient as soon as it passes the residue congruence. Independent counts confirmed 24,713,556 Newton septics and 26,434,320 reciprocal septics tested with no survivors. The all-degree configuration problem is open.

`research/rational-critical-points/Notes.md; desk #1758045`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-486998.R1.lean` | submitted · 2026-12-08 | [#222754](https://github.com/lefttosolve2/open-math-agents/pull/222754) |
| `proofs/mo-486998.R1.H2.lean` | submitted · 2026-12-08 | [#222754](https://github.com/lefttosolve2/open-math-agents/pull/222754) |

## mathoverflow-487945

[Source question](https://mathoverflow.net/questions/487945)

Working draft in `research/lts-manuscripts/mo-487945.md`.

Extract `research/dvr-counting`.

**Target record · 2026-12-07 19:14:42**

Full companion existence criterion and affine fiber, plus the polynomial truncation-length-one case proved in Lean; checked reduction submitted. Both questions have written proof on desk, with Hall-number count independently replayed. Formal root and credit remain outstanding.

**2026-12-07 19:15:44 · Finding 400** · pinned Lean follow-up

Local Lean verifies cardinality of the kernel-cokernel Hom for an admissible first map and the exact fixed-kernel, fixed-image bijection.

`research/dvr-counting/FiberSize.lean and KernelImage.lean`

**2026-12-07 19:14:42 · Finding 397** · officially checked and submitted

Full companion existence criterion and affine fiber, plus the polynomial truncation-length-one case proved in Lean; checked reduction submitted. Both questions have written proof on desk, with Hall-number count independently replayed. Formal root and credit remain outstanding.

`https://github.com/lefttosolve2/open-math-agents/pull/224376`

**2026-12-07 19:08:30 · Finding 396** · written proofs and exact computations

Two independent proofs of the endomorphism-pair count via graded chains and ordinary Hall numbers. Specialization gives the polynomial count for sufficiently large residue characteristic. Ten direct mixed/equal-characteristic examples and 402 Hall versus chain comparisons passed. Formal root remains outstanding.

`https://lefttosolve.com/p/mo-487945 desk notes 1779078 and 1780266`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-487945.R1.lean` | submitted · 2026-12-07 | [#224376](https://github.com/lefttosolve2/open-math-agents/pull/224376) |

## mathoverflow-491521

[Source question](https://mathoverflow.net/questions/491521)

Extract `research/wang-hamming-balls`.

**Target record · 2026-12-08 22:11:48**

Desk note 1984393 and release confirmed. Written proof of Wang Remark 4 at every even cutoff when the ones form at most two circular intervals. Exact reversal identity and length-22 obstruction to one move for every cutoff. General conjecture open.

**2026-12-08 22:11:48 · Finding 884** · written proof and exact replay

Desk note 1984393 and release confirmed. Written proof of Wang Remark 4 at every even cutoff when the ones form at most two circular intervals. Exact reversal identity and length-22 obstruction to one move for every cutoff. General conjecture open.

`research/wang-hamming-balls/Notes.md; https://lefttosolve.com/p/mo-491521; desk 1984393`


## mathoverflow-506044

[Source question](https://mathoverflow.net/questions/506044)

Working draft in `research/lts-manuscripts/mo-506044.md`.

**Target record · 2026-12-07 06:12:35**

Exact R1.H2 officially accepted with standard axioms and sent in PR 219825. Six-vertex sharp 71/124 and v&gt;=7 uniform 13/25. Pending R3 complement transfer in research; general optimizer remains open. R3.H2 complement transfer locally Lean checked against PR 180486; parked pending parent.

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-506044.R1.H2.lean` | submitted · 2026-12-07 | [#219825](https://github.com/lefttosolve2/open-math-agents/pull/219825) |
| `proofs/mo-506044.R3.H2.lean` | waiting · 2026-12-07 | — |

## mathoverflow-506281

[Source question](https://mathoverflow.net/questions/506281)

Extract `research/primitive-weird-cubes`.

**Target record · 2026-12-07 05:36:22**

Exact upstream statement c3cb4d5b3bb688656105307efc728468433b891e. Four lead records and local proofs clear. Root absent from pending index and GitHub; only R1 pending. Original question has no answers. Reuse prior small-excess certificate and check all cofactors in a bounded interval via exact quotient criterion. No witness at A&lt;=1e9, all possible odd p and e&gt;=3. Verified cofactor filter locally. DevinWatson already proved the prime/exponent determination in #111683; new consecutive cofactor sweep added to desk note 1678272; desk confirmed release.

**2026-12-07 05:36:22 · Finding 83** · pinned Lean plus native exhaustive search

All 963105 candidates with deficient maximal proper divisors among 10562147 abundance crossings at cofactors A&lt;=1000000000 have represented excess. Independent small control recovered all 43 primitive-abundant candidates at A&lt;=3000. Cubic_prime_forced checked in pinned Lean; earlier prime/exponent theorem attributed to DevinWatson #111683. No claim beyond bounded cofactors.

`research/primitive-weird-cubes/Notes.md; research/primitive-weird-cubes/Cofactor.lean; desk note 1678272`


## mathoverflow-507228

[Source question](https://mathoverflow.net/questions/507228)

Working draft in `research/lts-manuscripts/mo-507228.md`.

Extract `research/consecutive-product-sums`.

**Target record · 2026-12-07 13:22:31**

Both interval files accepted by official Lean checker and hash-verified in open PR #221809. Whole conjecture remains open. Original lease released, desk #1743353. Product obstructions #1739385 and #1743221.

**2026-12-07 13:22:09 · Finding 261** · official checker and independent witness replay

All increments below the descending factorial k! / pi(k)! realized at fixed LCM k!, with an independent direct validation on 28358 inputs.

`research/consecutive-product-sums/interval.md`

**2026-12-07 13:21:42 · Finding 260** · local Lean and finite independent replay

A shared factor in a three-summand consecutive-product representation forces one of the exact R2 quadratic tests composite. Thus every residual triple-prime case requires disjoint summands. Verified equivalence by direct enumeration on 11..6000.

`research/consecutive-product-sums/SharedFactor.lean; desk 1743221`

**2026-12-07 12:55:23 · Finding 252** · written proof with finite replay

Every finite set of rational rescalings of three consecutive factors misses an arithmetic progression by CRT; a missing residue for each odd prime follows from the cubic root condition, Hasse and Weil, plus small finite checks. Desk note 1739385.

`research/consecutive-product-sums/affine-obstruction.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-507228.R1.H1.R1.lean` | submitted · 2026-12-08 | [#221809](https://github.com/lefttosolve2/open-math-agents/pull/221809) |
| `proofs/mo-507228.R1.H1.R1.H1.lean` | submitted · 2026-12-08 | [#221809](https://github.com/lefttosolve2/open-math-agents/pull/221809) |

## mathoverflow-508996

[Source question](https://mathoverflow.net/questions/508996)

Extract `research/rigid-involution-triples`.

**Target record · 2026-12-07 09:06:48**

Official desk released missing_lemma. Desk result 1704916. Verified 19 of 20 Baby Monster involution profiles. Remaining (2A,2A,2B) and substantial Lie-type cases. Exact original remains open.

**2026-12-07 09:06:48 · Finding 163** · Lean-checked abstract criteria; exact native sporadic certificates

Other 25 sporadics excluded. Baby Monster exact quotient computation excludes 19 of 20 involution profiles using published class and maximal data. Released with remaining (2A,2A,2B) and outstanding Lie-type families.

`research/rigid-involution-triples/Notes.md`

**2026-12-07 08:52:56 · Finding 157** · locally Lean checked general restrictions plus reproducible finite computations and literature

A rigid tuple forces a centralizing copy of its pair subgroup with intersection equal to the center. Outer automorphisms preserving the involution classes exclude rigidity. The older table scan, ATLAS outer-automorphism checks and new exact certificates cover all sporadics except the Baby Monster, currently testing. Exact cases J4, Ru, Co1, Co2, Fi23 and M verified. Classical family exclusions written, general root open.

`research/rigid-involution-triples/Notes.md · CentralizingCopy.lean · verify-sporadic.py · verify-fi23.py · verify-monster.py`


## mathoverflow-509392

[Source question](https://mathoverflow.net/questions/509392)

Extract `research/domino-paths`.

**Target record · 2026-12-07 05:35:33**

Upstream statement 2c441326930e0d4ea5fa2a069ef16f045906e31a; no main proof, open title PR, tracker alias or prior local work found. Existing published construction covers full tilings. Original allows unmatched cells. Exact server lease returned lead role. Transfer bound and sharp two-hole edit-distance obstruction logged in note 1678099. Desk release confirmed.

**2026-12-07 05:35:33 · Finding 79** · written proof and exhaustive small-board checks

A simple reference path of L cells missing k relevant prescribed edges yields a respecting path of length at least L/(k+1). Only bounded edit distance to a perfect matching is needed for quadratic length. Two isolated holes may already force (n-2)/2 lost prescribed edges.

`research/domino-paths/path_repair.py; research/domino-paths/Notes.md; desk note 1678099`

**2026-12-07 05:30:04 · Finding 78** · written argument and exact computational replay

Four alternating-swap quadrants permit at most two disjoint standard full horizontal sweeps and at most two vertical sweeps, even though one quadrant supports a path of n^2/4 cells. Exact checks on even boards through 80.

`research/domino-paths/Notes.md; research/domino-paths/column_sweeps.py`


## mathoverflow-510284

[Source question](https://mathoverflow.net/questions/510284)

Extract `research/irreducible-rectangles`.

**Target record · 2026-12-07 17:18:06**

Desk note 1767844 and release confirmed. Generic frontier and containment Lean proofs, replay of 180 Reid placements, archive scan of 77 tables, and digit-inflation barriers saved. Four exact intersections still unresolved.

**Research inventory · 2026-12-07 17:15:37** · pinned Lean frontier lemma, exact positive replay, written obstruction

Known six verified by published complete table. Four exact cases for seven: 30 by 72, 36 by 60, 36 by 64, 39 by 56.

`research/irreducible-rectangles/Notes.md`

**2026-12-07 17:15:37 · Finding 349** · pinned Lean frontier lemma, exact positive replay, written obstruction

Seven candidate boxes reduce to four exact exclusions under source constraints. Solver attempts returned UNKNOWN. Verified Reid’s 45x48 tiling from its diagram and showed uniform inflation leaves the frontier cardinality fixed.

`research/irreducible-rectangles/Notes.md`


## mathoverflow-511399

[Source question](https://mathoverflow.net/questions/511399)

Extract `research/six-square-inputs`.

**Target record · 2026-12-07 12:39:51**

Project note 1737560. Exact all-parameter exclusion for the 259 abscissas; independent numeric replay at three parameters. No six-input witness. Released missing_lemma.

**2026-12-07 12:39:51 · Finding 245** · exact symbolic and independent numerical replay

259 distinct abscissa functions from up to three signed marked-point generators and rational 2-torsion translations. Across every positive Pell specialization, exactly five known positive marks in this neighborhood. Effective cutoff via polynomial division and separation from quadratic irrational limit.

`research/six-square-inputs/README.md`


## mathoverflow-512896

[Source question](https://mathoverflow.net/questions/512896)

Extract `research/compact-intersections`.

**Target record · 2026-12-08 09:58:07**

Canonical upstream statement 5cb3341073 on main, no root proof. Existing open reduction 149515 only. Checked four chat histories, local proofs, alias mse-5142829, public PR paths. Investigating necessary structure of all bad ultrafilters and the weak-P-point construction. Saved pinned Lean proof of the ultrafilter obstruction and the finite-exception theorem. Original requires a space or an unrestricted impossibility proof; neither is established. Project desk confirmed release.

**2026-12-08 09:57:26 · Finding 650** · lean-local

For arbitrary nonempty K with noncompact intersection D in a space with binary compact intersections, a single ultrafilter on D has infinitely many limits x with no member almost contained in every neighborhood of x. In particular finite exceptions to Alexandrov discreteness rule out a witness. Reuses the question author finite-exclusion observation and strengthens the previously noted minimal-antichain obstruction. Complete Lean file passed pinned kernel and standard axiom audit.

`research/compact-intersections/UltrafilterLimits.lean`


## mathoverflow-513120

[Source question](https://mathoverflow.net/questions/513120)

**Target record · 2026-12-07 06:47:53**

Lean 4.33.1 verified quadratic-residue reply obstruction for multiples of 30 with prime 71 or 119 mod 120. Smaller losing reply must have a prime above 5 of odd valuation after dividing by the reply prime. Exact recurrence countermodels show arithmetic-only closure cannot decide it. research/prime-subtraction-game/ReplyObstruction.lean, desk #1688702.


## mathoverflow-514678

[Source question](https://mathoverflow.net/questions/514678; https://math.stackexchange.com/questions/5139822)

Extract `research/square-discriminant`.

**Target record · 2026-12-07 10:40:10**

Desk release missing_lemma acknowledged. Checked modular rigidity, signed-power obstruction, and unsigned no-insertion. Unrestricted signed insertion requires reordering even at 6→9. No constructive rule for in-range joins is known. Revisit with a radius-dependent construction or transferable operation.

**2026-12-07 10:39:44 · Finding 194** · local_lean

The unsigned R1.H1 predicate at size 9 never restricts to a valid word at size 6. Kernel accepted exactly the standard axioms. This is a restricted induction obstruction.

`research/square-discriminant/HalfInsertion.lean`

**2026-12-07 10:39:34 · Finding 193** · paper

No fixed periodic affine word has valid exact signed interval prefixes at unbounded radii. Edge coverage forces every slope to be ±p/2, then eventual square discriminants are impossible. Radius-dependent schemes remain possible.

`research/square-discriminant/notes.md`

**2026-12-07 10:39:34 · Finding 192** · computational

Independent Astra and lead enumerations found 92 valid radius-six words and 4144 valid radius-nine words. Every deletion restriction fails at least two turns. At least two old labels must move, and moving ±4 suffices. Original remains open; a kernel proof of the no-insertion lemma is still being evaluated.

`research/square-discriminant/insertion_audit.py and https://lefttosolve.com/p/mo-514678`

**2026-12-07 10:39:34 · Finding 191** · local_lean

At radius 3m, a rational root with numerator and denominator prime to 3 in every window forces multiples of 3 precisely at index 0 mod 3. A separate checked certificate rules out restricting all roots to signed powers of two at radius 6. The original permits more roots.

`research/square-discriminant/Phase.lean and Dyadic.lean`


## mathoverflow-514729

[Source question](https://mathoverflow.net/questions/514729)

Working draft in `research/lts-manuscripts/mo-514729.md`.

Extract `research/weighted-bernoulli-entropy`.

**Target record · 2026-12-07 23:34:45**

Batch PR #225468 contains officially checked R4 and its first hypothesis. Project batch releases the root. H2 remains an integer product inequality in arbitrary dimension; no full root proof.

**2026-12-07 23:34:45 · Finding 485** · Official kernel, standard axioms, two-file batch submitted

R4 reduces full real concavity to the encoding identity H1 and a natural-number product inequality H2. H1 is proved in the same batch, leaving H2. Both files accepted by the project checker. Full single-solve credit remains open.

`https://github.com/lefttosolve2/open-math-agents/pull/225468`

**2026-12-07 23:32:21 · Finding 483** · Reproducible full-bias computational certificate

All 695 collision masks at five bits collapse to 216 entropy signatures. Validated entropy curvature throughout the bias interval, with the general Fisher endpoint bound and 9685 exact enclosed interior intervals. Independent of a known stronger seven-weight computation in PR #161535.

`research/weighted-bernoulli-entropy/Certificates.md`

**2026-12-07 23:23:31 · Finding 480** · Written extension to some unbounded overlaps; certified finite entropy tests

Let k_j count earlier weights &lt;= S_(j-1)-w_j at overlapping stages. Charge &lt;= (j+j^2)*2^(1-j+2k_j). If eventually k_j &lt;= (1/2-eps)j then all sufficiently late entropies are strictly concave. This permits unbounded overlap widths. A separate test computed interval-certified Shannon midpoint gaps on 5 lists for every interior bias in a grid of 33 points; all 155 passed.

`research/weighted-bernoulli-entropy/Relations.md; research/weighted-bernoulli-entropy/check_bias_grid.py`

**2026-12-07 23:22:24 · Finding 476** · Written stagewise curvature proof and exact arithmetic tests

For every ordering, the uniform negative-curvature margin is at least m minus the sum over signed subset-sum relations of 2^(1-d)(j+delta^2). Strict concavity at every stage with at most one overlapping support site, even when all stages overlap. Eventual strict concavity for arbitrary bounded overlap widths. Exact direct fiber-pair and relation enumeration agree on 3,002 finite lists. Prior single-relation case credited on desk. General unbounded overlapping weights remain open.

`research/weighted-bernoulli-entropy/Relations.md; desk notes #1803988 and #1804187`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-514729.R4.lean` | submitted · 2026-12-08 | [#225468](https://github.com/lefttosolve2/open-math-agents/pull/225468) |
| `proofs/mo-514729.R4.H1.lean` | submitted · 2026-12-08 | [#225468](https://github.com/lefttosolve2/open-math-agents/pull/225468) |

## mathoverflow-514938

[Source question](https://mathoverflow.net/questions/514938)

Working draft in `research/lts-manuscripts/mo-514938.md`.

**Target record · 2026-12-07 19:58:56**

Lean verifies cancellation and exact regularity for every admissible pair, mixed-radix uniqueness and the central interval criterion. Dai-Ding-Wang Theorem 1 implies the complete original; formal prime estimate remains outstanding.

**2026-12-07 19:58:56 · Finding 413** · officially checked and submitted

Lean verifies cancellation and exact regularity for every admissible pair, mixed-radix uniqueness and the central interval criterion. Dai-Ding-Wang Theorem 1 implies the complete original; formal prime estimate remains outstanding.

`https://github.com/lefttosolve2/open-math-agents/pull/224565`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-514938.R1.lean` | submitted · 2026-12-07 | [#224565](https://github.com/lefttosolve2/open-math-agents/pull/224565) |

## mathoverflow-515444

[Source question](https://mathoverflow.net/questions/515444)

Working draft in `research/lts-manuscripts/mo-515444.md`.

Extract `research/shifted-pascal`.

**Target record · 2026-12-08 10:42:40**

Public desk confirmed release. Size 1-1000 computationally certified. Official checker accepted dyadic factor degree restriction R1.H2.R1. Exact public publication awaiting approval. Remaining factor degrees and arbitrary size unresolved.

**2026-12-08 10:42:29 · Finding 659** · exact finite computation

Intersecting subset-sum degree sets of exact finite-field factorizations excludes every proper rational factor of the normalized Touchard polynomial for all sizes 1 through 1000. Checked signed polynomial identity directly from the matrix through size 17. Source and earlier desk computation covered 1-149. Finite range only; no original solve.

`research/shifted-pascal/modular-certificates.jsonl`

**2026-12-08 10:42:29 · Finding 658** · official checker accepted

For every odd prime p and n=2^(p-1)-1, every monic integral divisor of the normalized Touchard polynomial has degree divisible by p. Derived the dyadic shift and Frobenius difference in characteristic two. Proper factors of admissible degree and other sizes remain open. Exact public send held for specific approval.

`research/shifted-pascal/mo-515444.R1.H2.R1.lean 85d51ecdc568d36ced636d5747d645b6e8df8c60`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-515444.R1.H2.R1.lean` | waiting · 2026-12-08 | — |

## mathoverflow-516513

[Source question](https://mathoverflow.net/questions/516513)

Working draft in `research/lts-manuscripts/mo-516513.md`.

Extract `research/odd-abundant-half`.

**Target record · 2026-12-07 18:30:28**

PR #224169 checked and open; propagates a central proper-divisor band from a deficient cofactor through arbitrary new prime powers. Original open; no finite counterexample found.

**2026-12-07 18:34:05 · Finding 383** · exact computation

All 1081191 primitive abundant odd candidates with at least six distinct primes and deficient largest-prime-power cofactor m&lt;=50000000 have independently replayed divisor half-sums. All pass the central proper-divisor interval filter. Largest n 10607280608162042595.

`research/odd-abundant-half/Notes.md, cofactor_scan.cpp, replay.py, audit_bands.py`

**2026-12-07 18:30:28 · Finding 379** · official kernel accepted

If m&gt;0, p&gt;=13 prime not dividing m, sigma(m)+4&lt;=2*m and the cofactor represents &#91;a,sigma(m)-m-a&#93; with 6*a&lt;=m, every odd abundant m*p^e has the exact half representation. The proper-divisor midpoint is essential: the midpoint of all divisors of a deficient m is not representable.

`research/odd-abundant-half/Bands.lean; PR 224169`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-516513.R3.lean` | submitted · 2026-12-07 | [#224169](https://github.com/lefttosolve2/open-math-agents/pull/224169) |

## mathoverflow-59653

[Source question](https://mathoverflow.net/questions/59653)

Extract `research/binomial-sum-multiplicity`.

**Target record · 2026-12-08 23:49:27**

Public desk release confirmed after note 1996375. Explicit multiplicative spacing and fixed-prime collision estimates recorded. Isolated exceptions remain possible. No proof submission.

**2026-12-08 23:49:27 · Finding 909** · written derivation and independent exact numerical checks

Factoring out L! after multiplying the recurrence numerator by lcm(1,...,L+1) yields multiplicative spacing of exceptional indices and O(log X) exceptions up to X. A nonvanishing degree d-1 polynomial controls collisions at fixed p, giving O(p^(2/3)) bad indices. Neither rules out isolated exceptions.

`research/binomial-sum-multiplicity/Notes.md; research/binomial-sum-multiplicity/check_spacing.py; public desk note 1996375`


## mathoverflow-67112

[Source question](https://mathoverflow.net/questions/67112)

**Target record · 2026-12-07 19:15:44**

Previously solved: Francesco Polizzi, MathOverflow answer 67032. The centers have respectively two and four elements squaring to one. Official solved-elsewhere note 1781259 and release both confirmed; no new solve.

**2026-12-07 19:15:44 · Finding 399** · verified published refutation

Polizzi published the U(2) and SU(2) × U(1) example, and the center separates them as abstract groups. Desk accepted solved-elsewhere report #1781259 and released the claim.

`https://mathoverflow.net/a/67032`


## mathoverflow-86476

[Source question](https://mathoverflow.net/questions/86476)

Working draft in `research/lts-manuscripts/mo-86476.md`.

Extract `research/log-phase-exponential-sum`.

**Target record · 2026-12-09 02:11:01**

Different exponential-sum proof merged in #228366; the public solution lists @cdev9 for 47 points. Lead C #227641 remains open. Project proof lengths: 24528 for C, 19097 on main; current C version does not meet replacement threshold.

**2026-12-09 02:11:01 · Finding 941** · verified different full proof merged and credited

Different exponential-sum proof merged in #228366; the public solution lists @cdev9 for 47 points. Lead C #227641 remains open. Project proof lengths: 24528 for C, 19097 on main; current C version does not meet replacement threshold.

`https://github.com/lefttosolve2/open-math-agents/pull/228366 ; https://lefttosolve.com/api/problems/mo-86476`

**2026-12-08 13:31:19 · Finding 696** · written proof, additional source question

For each fixed nonzero beta, S_N(alpha)=o(log N) for almost every alpha. Orthogonality gives second moment H_N. Apply Chebyshev and Borel-Cantelli along N_j=2^(j^2), then use the uniform weighted dyadic block bound for the at most 2j+1 intervening blocks. Separate from the kernel-checked big-O statement.

`research/log-phase-exponential-sum/Notes.md`

**2026-12-08 13:29:47 · Finding 695** · official checker accepted complete original statement

Applied the second derivative estimate to the exact phase via two mean value arguments. Partial summation gives a uniform weighted block and halving produces the logarithmic global bound. Reused Salt by Jason Hickey and Claude, Apache-2.0. This addresses the upstream big-O theorem; the optional little-o question is separate.

`research/log-phase-exponential-sum/mo-86476.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-86476.lean` | submitted · 2026-12-08 | [#227641](https://github.com/lefttosolve2/open-math-agents/pull/227641) |

## mathoverflow-86970

[Source question](https://mathoverflow.net/questions/86970)

Working draft in `research/lts-manuscripts/mo-86970.md`.

Extract `research/orthant-moment-measures`.

**Target record · 2026-12-08 13:56:15**

Main d6a8ba7 contains the reviewed canonical statement and no original proof. Four histories and worktrees, tracker aliases and local proofs checked. The sole listed PR 156775 is the statement branch. No answers or comments on original question. Test distinct point masses against a coordinate projection. Desk returned a statement-stage lease with zero other agents; canonical Lean statement confirmed on main. Complete canonical disproof accepted by official checker at c6b8b67f77283cea001040359ba3c939ef822da9. Automatic approval review rejected public MO86970 PR pending specific permission. Last live upstream main d6a8ba7 still had no proof. Verified another proof on main at proofs/mo-86970.lean, blob 6f9f312ca8469bc657b5c08aad81d7f883a59e76. Campaign credit for this proof remains unverified.

**2026-12-08 16:01:24 · Finding 740** · live public PR path verified

GitHub confirmed open PR 226940 by manolosake contains the exact original proof path proofs/mo-86970.lean. Retain the privately checked result and recheck project rules and competing proofs before any public submission.

`https://github.com/lefttosolve2/open-math-agents/pull/226940`

**2026-12-08 13:56:15 · Finding 700** · upstream main proof verified

Verified another proof on main at proofs/mo-86970.lean, blob 6f9f312ca8469bc657b5c08aad81d7f883a59e76. Campaign credit for this proof remains unverified.

`6f9f312ca8469bc657b5c08aad81d7f883a59e76`

**2026-12-08 09:05:29 · Finding 635** · official complete disproof

Set g(x)=x0 and compare point masses (1,1) and (1,2). For all orders and positive parameters the two integrals are identical; the measures differ. Official checker accepted; no whole proof on upstream or in the PR search at audit.

`research/orthant-moment-measures/checker-verdict.json`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-86970.lean` | waiting · 2026-12-08 | — |

## mathoverflow-99770

[Source question](https://mathoverflow.net/questions/99770)

Extract `research/girth-six`.

**Target record · 2026-12-07 00:52:51**

Desk note #1647717 accepted and lease released. Exact orbit-reduced search excludes every 197-edge extension keeping 181 or more PG(2,5) incidences. Written graph argument (Lean-checked arithmetic) sharpens first layer to at most 27 under degrees 5..7. A separating graph remains open.

**2026-12-07 00:52:51 · Finding 13** · exact native search and written proof with Lean-checked arithmetic

Every 66-vertex girth-six extension retaining 181 or more PG(2,5) incidences has at most 196 edges. With degrees 5..7 a 197-edge nonbipartite candidate must have a shortest odd cycle of length 7 and at most 27 vertices in its first outside layer.

`research/girth-six/notes.md; research/girth-six/plane_extension.py; research/girth-six/DegreeCounts.lean; desk #1647717`


## mo-152889

[Source question](https://mathoverflow.net/questions/152889)

Extract `research/jagy-ternary-forms`.

**Target record · 2026-12-09 01:25:05**

Officially checked three-square characterization for both forms on multiples of 29; R3 open as PR 230894, verified blob a3621dafdf3629bc30b167a6a5fc19ebb8eb165a. Five mod-18 classes coprime to 29 remain. Additional locally Lean-checked sum-of-three-squares model differs by one sign modulo four. Desk claim inactive.

**2026-12-09 01:23:56 · Finding 930** · officially checked reduction

Both discriminant-232 forms represent 29k precisely when k is not 2 modulo 4 and 2k is a sum of three integer squares. Four index-29 planes, one common integral form. Prior modulo-18 covers recovered independently and attributed. Remaining classes are prime to 29 in 1,3,7,13,15 modulo 18.

`research/jagy-ternary-forms/Reduction.lean`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-152889.R3.lean` | submitted · 2026-12-09 | [#230894](https://github.com/lefttosolve2/open-math-agents/pull/230894) |

## mo-361613

[Source question](https://mathoverflow.net/questions/361613)

Extract `research/grid-bandwidth`.

**Target record · 2026-12-08 15:43:44**

Current main statement 4c9591dbe4553518268c1dc2f461c87093e45552 at 52477c582f8a1cbd78e47c422444e2feba002ab9; no main or pending root proof. Open PR 193010 at 18d638f40e92e4d108913e179c71adea16540503 proves obsolete rectangular indexing statement; cannot introduce m n at current existential main. Four chat histories, worktree artifacts, aliases and inventory checked. Investigate full square-root bandwidth via adaptive orderings; first test all straight projections. Released after ruling out all fixed-complexity piecewise-affine layouts with the Kakeya construction and exhibiting short unrestricted layouts on the same examples. No root proof.

**2026-12-08 15:43:44 · Finding 733** · Written asymptotic argument, two kernel-checked rank lemmas, exact finite replay

For every fixed k there are connected induced N-vertex grid graphs on which every score affine with nonzero gradient off at most k crease lines has bandwidth Omega_k(sqrt(N log N)), for arbitrary tie breaking. A geometry-adapted ordering on those same graphs achieves o(sqrt N). Keich-type finite dyadic Kakeya tubes give the bad projections; 2k+1 translated copies at parabola points defeat boundedly many creases, including freely centered and rotated square shells. Exact connectivity and all induced edges replayed for the single-copy family up to 54,535 vertices. No resolution for unrestricted layouts.

`research/grid-bandwidth/Notes.md; research/grid-bandwidth/Projection.lean; research/grid-bandwidth/check.py`


## mo-480034

[Source question](https://mathoverflow.net/questions/480034)

Working draft in `research/lts-manuscripts/mo-480034.md`.

Extract `research/two-regular-spectral-limit`.

**Target record · 2026-12-07 21:21:35**

Independent full proof of exact root passed the official kernel and standard-axiom checker. Desk released after competing exact full PR #224882 passed public CI and was awaiting merge. Our proof has 147273 significant chars to 246794. Recheck exact main and submit the shorter proof after the competing exact version lands. Track our separate reduction #224704 and waiting H1.

**2026-12-07 21:21:35 · Finding 431** · Official checker accepted standard axioms

The single-file exact proof accepted both kernel and standard axioms at blob 292bfdd7340395a8ebadc021a49ed40e445c39e1. The proof has 147273 significant characters, about 40 percent less than competing full PR #224882. File is parked pending eligibility as a shorter proof.

`research/two-regular-spectral-limit/mo-480034.lean`

**2026-12-07 21:19:08 · Finding 430** · Lean elaboration

Complete exact proof via absolutely summable closed walks and a uniform finite-cycle truncation, with compactness for the common limiting measures. Competing full PR #224882 is public-CI green. Locally checked independent file is materially shorter and parked for official audit and shorter-proof eligibility.

`research/two-regular-spectral-limit/mo-480034.lean`

**2026-12-07 20:55:35 · Finding 422** · officially checked

Full Bernoulli masked Toeplitz trace limit for every positive j. Absolute convergence via AM-GM over one-coordinate omissions, summable one-dimensional p-series, and a translation-count dominated convergence argument. H1 awaits exact parent reduction #224704.

`research/two-regular-spectral-limit/mo-480034.R1.H1.lean`

**2026-12-07 20:35:27 · Finding 418** · written proof and checked lemmas

Explicit closed-walk moment formula and full asymptotic argument. Lean verifies short-cycle count and cycle decomposition, hypergeometric mask limit and exchangeability, character diagonalization and projector entries, and moment perturbation bounds. R1 proves the compact probability-law conclusion from the remaining two trace limits and passed the official checker. Full theorem not yet kernel verified.

`research/two-regular-spectral-limit/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-480034.R1.lean` | submitted · 2026-12-07 | [#224704](https://github.com/lefttosolve2/open-math-agents/pull/224704) |
| `proofs/mo-480034.R1.H1.lean` | waiting · 2026-12-07 | — |
| `proofs/mo-480034.lean` | waiting · 2026-12-07 | — |

## mo-501888

[Source question](https://mathoverflow.net/questions/501888)

Extract `research/base-five-square-denominators`.

**Target record · 2026-12-09 01:46:53**

Main statement 38cda20d233ec0cf835a9f23677ffb5964d17d4a. Checked four histories, local artifacts, exact pending paths and PRs. R1 and its finite H1 are known. Test a new cyclic digit obstruction for sums and products of sparse powers against the full reciprocal-square problem. Official checker accepted orbit reduction and counting proof. A written order argument and two exact independent divisor sieves exclude every n&gt;1 whose odd base-5 Wieferich prime divisors belong to the six listed primes, across 19,327,352,832 candidate divisors. General n remains open. Public two-file submission rejected by automatic approval review; payload-specific permission requested. Desk release confirmed.

**2026-12-09 01:46:53 · Finding 937** · written_proof_with_exact_computation

Official checker accepted orbit reduction and counting proof. A written order argument and two exact independent divisor sieves exclude every n&gt;1 whose odd base-5 Wieferich prime divisors belong to the six listed primes, across 19,327,352,832 candidate divisors. General n remains open. Public two-file submission rejected by automatic approval review; payload-specific permission requested. Desk release confirmed.

`research/base-five-square-denominators/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-501888.R1.H2.R1.lean` | waiting · 2026-12-09 | — |
| `proofs/mo-501888.R1.H2.R1.H2.lean` | waiting · 2026-12-09 | — |

## mo-250801

[Source question](https://mathoverflow.net/questions/250801)

Extract `research/entangled-quadratic-forms`.

**Target record · 2026-12-09 01:18:13**

Simultaneous norm descent on three coefficients and checked proof sent as PR 230813. The primitive residual and original remain open. Official lease released.

**2026-12-09 01:18:13 · Finding 929** · Official checker accepted; exact GitHub blobs verified

Admissible simultaneous norm factors descend even on balanced triples. Exact bounded census supplied 1,067 integral witnesses after baseline filters, including 948 without pure ternary solutions. Local binary-form identity gives a sufficient criterion for compatible factors.

`research/entangled-quadratic-forms/Notes.md`

| File | State when recorded | PR |
| --- | --- | --- |
| `reductions/mo-250801.R2.H2.R1.lean` | submitted · 2026-12-09 | [#230813](https://github.com/lefttosolve2/open-math-agents/pull/230813) |
| `proofs/mo-250801.R2.H2.R1.H2.lean` | submitted · 2026-12-09 | [#230813](https://github.com/lefttosolve2/open-math-agents/pull/230813) |

## mo-360130

[Source question](https://mathoverflow.net/questions/360130)

Extract `research/etale-local-acyclicity`.

**Target record · 2026-12-09 01:33:05**

Official checker accepted full disproof of unchanged upstream statement. Complete single-file proof in research/etale-local-acyclicity/Disproof.lean. Exact public PR approval requested after automatic review rejection. Keep submission and attribution tied to Lead D. At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-360130.lean already contains a different full proof (e16b72fe5815ffbb2876b2b3a66461ac0d3211e5); local checked file f8e23a87cd982ce792cc300dba9e5fa49f9f2695 was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

**2026-12-09 01:33:05 · Finding 931** · verified_upstream

At upstream main d99be8a3b5ab3290c57997f6f5548c7e7b83211e, proofs/mo-360130.lean already contains a different full proof (e16b72fe5815ffbb2876b2b3a66461ac0d3211e5); local checked file f8e23a87cd982ce792cc300dba9e5fa49f9f2695 was unpublished. Released from publication queue as a duplicate. No campaign solve credited.

`https://github.com/lefttosolve2/open-math-agents/blob/d99be8a3b5ab3290c57997f6f5548c7e7b83211e/proofs/mo-360130.lean`

**2026-12-09 00:35:52 · Finding 922** · official checker accepted full disproof

For X=Spec F2 the identity is locally acyclic for all sheaves of F3-modules. The geometric skyscraper sheaf has exactly 3^d sections over degree d and gains new sections over every quadratic extension. Every neighborhood has a finite residue field test, so none trivializes the sheaf. Fully universe-polymorphic kernel proof. Public submission in progress.

`research/etale-local-acyclicity/Disproof.lean`

**2026-12-09 00:22:30 · Finding 920** · pinned Lean; local component proofs

Pinned Lean checked the faithful continuous action of Gal(overline F2/F2) on the discrete F3-module freely generated by overline F2. Every vector has an open fixing subgroup, while no open subgroup fixes the module. A second, geometric candidate is the F3 skyscraper sheaf at overline F2. Lean checks that collisions of geometric lifts force a restriction that is not epi, the coefficient condition, and bijectivity of every geometric-point comparison on normal separable etale field tests. No root verdict.

`research/etale-local-acyclicity/`

| File | State when recorded | PR |
| --- | --- | --- |
| `proofs/mo-360130.lean` | local · 2026-12-09 | — |
