# Literature review

As of 2026-12-28. The review starts with the 48 results originally highlighted in Discoveries and includes subsequent comparisons supplied with individual proof packages. These comparisons record the searches reported by contributors. Independent review of the additional claims remains pending.

Of 91 cases, 78 had no earlier match in the sources checked. We found 8 earlier solutions and 2 direct consequences of earlier work. Priority remains unclear in 3 cases. The 78 include 47 conjectures proved and 10 disproved across 54 problems, plus 24 other findings.

**No earlier match found** is a search result. Historical priority remains unproven.

[Online review](https://sarveshkapre.com/discoveries/literature/) · [Searches and sources](data/priority-review.json) · [Catalog at the start of the review](https://github.com/sarveshkapre/discoveries/blob/56cb002aa1524042dfd073cb30937e3ded5a7d60/data/records.json)

- [Earlier solutions (8)](#group-earlier)
- [Direct consequences of earlier work (2)](#group-consequence)
- [Unresolved priority (3)](#group-unclear)
- [Conjecture resolutions with no earlier match found (54)](#group-answer)
- [Other findings with no earlier match found (24)](#group-advance)

## How the comparisons work

For each case, the search started from the original question, relevant names and statement, with separate Crossref and DataCite searches. Follow-up searches used arXiv, public proofs and repository histories, OEIS entries, preprints and citations where relevant.

The comparison uses publicly dated arguments, including AI-assisted work and formal proofs. A statement alone does not establish a solution. A matching abstract without an accessible proof leaves priority unresolved. Catalog dates identify entries and may differ from the first public proof. Commit dates and preprint dates help establish chronology, but may not identify the first public disclosure. Dates without a year refer to 2026.

An earlier special case narrows the claim. A new proof or Lean check can add value even when an earlier argument gives the same result. Joint work counts once. Failure to find a match cannot establish priority. This review does not certify correctness or peer review.

<a name="group-earlier"></a>

## Earlier solutions (8)

<a name="oeis-a396846-mod-three"></a>

### Hanna’s modulo-three rule

A396846(n) is 1 modulo 3 at powers of three and 0 elsewhere.

**Earlier solution.** A September 13 TruReTuring note on the modulo-eight conjecture explicitly derives F = x + F³ and proves uniqueness, giving this modulo-three rule. Kapre supplies a separate all-index Lean proof. Volkopat also preceded the companion A397245 result.

Proved — Hanna · A396846

[Work reviewed](<https://sarveshkapre.com/papers/hanna-mod-three/>) · [OEIS A396846](<https://oeis.org/A396846>) · [September derivation](<https://github.com/the-omega-institute/trureturing/blob/27ddd50e6105af0af1e0fb4867e07bb63280d168/Library/Recurrence/hanna2026a396846.md#L17-L33>) · [Ternary support lemma](<https://github.com/the-omega-institute/trureturing/blob/c3a6d4fbfcfa028d8a9b9f3c4f6309022f6d26fc/D5/S3/Arith/TernaryTraceSupport.lean>) · [Volkopat · A397245](<https://github.com/lefttosolve2/open-math-agents/pull/33222>) · [Kapre’s Lean proof](<https://github.com/sarveshkapre/discoveries/blob/3fe4a25cd44f7ea54d8a8e7c676268b5d0072661/solves/hanna-factorial-limit/Congruences.lean>)

Catalog · 2026-12-06 · [oeis-a396846-mod-three](catalog/records/oeis-a396846-mod-three.md)

<a name="distinct-multiplicities"></a>

### Jovovic’s distinct multiplicities

The number of partitions of 2n whose distinct frequencies sum to n has Jovovic’s predicted asymptotic, including its leading constant.

**Earlier solution.** Shubham Milind Phal and Gemini’s December 7 Lean theorem gives the same leading constant and n^(−5/4) factor. Stone’s two-parameter estimate also covers the diagonal k = n. Kapre’s conditional law for the number of ones is a separate question.

Proved — Jovovic · A403226

[Work reviewed](<https://sarveshkapre.com/papers/distinct-multiplicities/>) · [OEIS A403226](<https://oeis.org/A403226>) · [Phal · oeis_a403226](<https://github.com/shubhamphal/oeis-a403226/blob/1a3545988b314280be1430c99cca8f0fd997aa36/OeisA403226.lean#L7978>) · [Stone · diagonal case](<https://github.com/blakestone-x/math/blob/a569134a77b879f956bdb66e84bd389beba37117/A403226/duplicate-frequency-penalty-1143/theorem.md>) · [ProveIt · background](<https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex>)

Catalog · 2026-12-26 · [distinct-multiplicities](catalog/records/distinct-multiplicities.md)

<a name="regular-polygons"></a>

### Pentagons on chords

Giavarina dos Santos’s count of regular pentagons in a regular 5n-gon holds in every residue class.

**Earlier solution.** Shubham Milind Phal and Gemini’s December 6 proof gives all four formulas, including the nine sporadic orbits and the split at multiples of 12. Kapre’s separate classification for polygons with six or more sides lies outside the pentagon conjecture.

Proved — Giavarina dos Santos · A401089

[Work reviewed](<https://sarveshkapre.com/papers/regular-polygons/>) · [OEIS A401089](<https://oeis.org/A401089>) · [Phal · four formulas](<https://github.com/shubhamphal/oeis-a401089/blob/0b5c3590c6602abbac87cfe0ee5b35ab5d0278d1/paper/oeis_a401089.tex>) · [Formalization](<https://github.com/shubhamphal/oeis-a401089/blob/0b5c3590c6602abbac87cfe0ee5b35ab5d0278d1/README.md>) · [Another prior proof](<https://github.com/study8677/obscure-conjectures/commit/118cf380f87c4b8c9d6395237330dbaca5499d8e>)

Catalog · 2026-12-26 · [regular-polygons](catalog/records/regular-polygons.md)

<a name="square-lengths"></a>

### Squares on chords

The counts by side length give Giavarina dos Santos’s total for squares in every regular 4n-gon.

**Earlier solution.** Shubham Milind Phal and Gemini give the same total on December 6, including the 32n correction at multiples of 15. Kapre also groups the squares by side length with multiplicities n, 4n and 12n. The count reviewed here is the total.

Proved — Giavarina dos Santos · A402844

[Work reviewed](<https://sarveshkapre.com/papers/square-lengths/>) · [OEIS A402844](<https://oeis.org/A402844>) · [Phal · total count](<https://github.com/shubhamphal/oeis-a402844/blob/078c7fde7ba7365a388453d5b35ca15cc171cf33/paper/oeis_a402844.tex>) · [Formalization](<https://github.com/shubhamphal/oeis-a402844/blob/078c7fde7ba7365a388453d5b35ca15cc171cf33/README.md>)

Catalog · 2026-12-26 · [square-lengths](catalog/records/square-lengths.md)

<a name="uz-c61-sharpness"></a>

### Extra unit colors · Ulas–Żmija 6.1

Both lower bounds hold, but equality in the second odd bound is impossible for m ≡ 15 modulo 16.

**Earlier solution.** An AI-assisted MathDB draft dated November 3 and archived November 19 proves the bounds and excludes equality for the entire class m ≡ 15 modulo 16, with the unit colors counted twice. Kapre’s December 12 work includes a Lean check for m = 15.

Disproved — Ulas–Żmija 6.1

[Work reviewed](<https://sarveshkapre.com/papers/colored-partitions-61/>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [MathDB 342364 · §2](<https://github.com/mjkang-estrella/math/blob/f72625fd84a4ba5b9128724f356bff20d008f295/openai-proof-research/frontier/campaigns/2026-10-27/new-discoveries-batch2/new-twenty-2026-10-31/mathdb-submissions/342364-valuation-differences-for-coloured-binary-partitions-the-ful/paper.pdf>) · [Formal statements](<https://github.com/mjkang-estrella/math/blob/f72625fd84a4ba5b9128724f356bff20d008f295/openai-proof-research/frontier/campaigns/2026-10-27/new-discoveries-batch2/new-twenty-2026-10-31/mathdb-submissions/342364-valuation-differences-for-coloured-binary-partitions-the-ful/SUBMISSION.md>) · [He · abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>)

Catalog · 2026-12-12 · [uz-c61-sharpness](catalog/records/uz-c61-sharpness.md)

<a name="bernoulli-square"></a>

### Luschny’s squarefreeness prediction

At index 1,589 in A403966 the residue modulo 1,709³ is 276 × 1,709². The term is divisible by a square.

**Earlier solution.** Two December 24 sources already use index 1,589 and prime 1,709. Pudipeddi’s Lean file proves nonsquarefreeness. The Nontheorems calculation also gives the exact exponent two. Kapre’s December 26 certificate verifies the same witness.

Disproved — Luschny · A403966

[Work reviewed](<https://sarveshkapre.com/papers/bernoulli-square/>) · [OEIS A403966](<https://oeis.org/A403966>) · [Pudipeddi’s Lean proof](<https://github.com/sivapudipeddi/oeis-conjecture-proofs/blob/59ba1877971e9a59f3f3911e65a26ce10e573959/lean/A403966.lean>) · [Nontheorems · first record](<https://github.com/nahatav/nontheorems/commit/28345a9002216a05e997a485423dfa7ad6323531>) · [Exact calculation](<https://github.com/nahatav/nontheorems/blob/4bcc86c068715ca5b749779b15640f63310ba2ca/notes/oeis-a403966.md>)

Catalog · 2026-12-26 · [bernoulli-square](catalog/records/bernoulli-square.md)

<a name="a395802-trihexagonal-shell"></a>

### Exley’s trihexagonal shell

A connected shell of 23 tiles surrounds 31, exceeding Exley’s proposed maximum of 29.

**Earlier solution.** Triviality exhibited 23 around 31 on September 20. Kapre’s November 28 record documents a Lean check of this size. On November 29, yiliya6 gave the family 12k − 1 around 9k² − 3k + 1. Setting k = r + 1 gives the December 5 paper’s family. Yiran Xu’s later minimum formula proves 31 optimal.

Disproved — Exley · A395802

[Work reviewed](<https://sarveshkapre.com/papers/trihexagonal-shell/>) · [OEIS A395802](<https://oeis.org/A395802>) · [Triviality · September 20](<https://github.com/sharonbasovich/norththehackers/blob/5d1ab5953561468ede0175476ed2f0c98ed80995/apps/web/lib/published-proofs.ts>) · [yiliya6 · November 29](<https://github.com/sharonbasovich/norththehackers/pull/13>) · [He · December abstract](<https://api.datacite.org/dois/10.5281/zenodo.24767312>) · [Xu · full formula](<https://github.com/rangergGod/a395802-trihexagonal-shells/blob/1938b5928a820dfeaab2672ba21ae86d3eebb029/paper/proof-en.tex>) · [Xu · minimum_all](<https://github.com/rangergGod/a395802-trihexagonal-shells/blob/1938b5928a820dfeaab2672ba21ae86d3eebb029/Trihex/Minimum.lean>)

Catalog · 2026-11-28 · [a395802-trihexagonal-shell](catalog/records/a395802-trihexagonal-shell.md)

<a name="factorization-poset-sign"></a>

### The sign of the factorization Möbius function

The value at 93,312 is −57, refuting the sign clause of Mirzavaziri–Yaqubi Conjecture 8.

**Earlier solution.** TruReTuring exhibited a different failure on November 19. On November 27 andrheabacor posted the same 93,312 witness and a Lean proof. Krstic also reported it on November 29. Kapre’s December 5 certificate independently checks all 1,752 states.

Disproved — Mirzavaziri–Yaqubi 8

[Work reviewed](<https://sarveshkapre.com/papers/factorization-poset-sign/>) · [Original question](<https://arxiv.org/html/2611.18194v1#S4>) · [TruReTuring, Nov 19](<https://github.com/the-omega-institute/trureturing/issues/31640>) · [Earlier Lean proof, Nov 27](<https://github.com/andrheabacor/open-conjecture-results/blob/42da500c96ffedcf96b20dd7d298ff0ccb05234a/OpenConjectures/MirzavaziriYaqubi8.lean>) · [Krstic, Corollary 3](<https://doi.org/10.5281/zenodo.24662812>)

Catalog · 2026-12-05 · [factorization-poset-sign](catalog/records/factorization-poset-sign.md)

<a name="group-consequence"></a>

## Direct consequences of earlier work (2)

<a name="oeis-a081097-recurrence"></a>

### Cloitre’s floor equation

Every nonsquare m ≥ 2 has a solution sequence with a periodic rational affine recurrence of each prescribed order r ≥ 2.

**Follows from earlier work.** Hu Tianze’s December 7 proof gives periodic rational order two. In §3, any two distinct admissible Pell vectors are independent. Taking lags 1 and r gives the prescribed recurrence, and independence from lag 1 forces a nonzero coefficient at lag r. This last step is an inference from Hu’s proof.

[Work reviewed](<https://sarveshkapre.com/papers/cloitre-floor-recurrences/>) · [OEIS A081097](<https://oeis.org/A081097>) · [Hu Tianze · proof](<https://github.com/Kepler16f/AI4Math-Exploration/blob/45515d629f392323c3673fa69b6ee30e9759b6b3/results/number-theory/oeis-a081097/paper/proof.zh.md>) · [Classification](<https://github.com/Kepler16f/AI4Math-Exploration/blob/45515d629f392323c3673fa69b6ee30e9759b6b3/results/number-theory/oeis-a081097/README.md>) · [Earlier m = 5 proof](<https://github.com/lefttosolve2/open-math-agents/pull/76426>)

Catalog · 2026-12-13 · [oeis-a081097-recurrence](catalog/records/oeis-a081097-recurrence.md)

<a name="lozenge-attainable-stencils"></a>

### The odd-column lozenge discrepancy

At k = 2r + 1 lozenges and side r, the polynomial exceeds the count by 2ʳ binom(r + 1, 2).

**Follows from earlier work.** In Cole Dexter’s November 29 paper, Eq. (1) leaves only the last power sum in the discrepancy. Substituting r + 1 in Lemma 3.1 gives Uᵣ₊₁ = 2ʳ binom(r + 1, 2). Kapre’s proof counts collisions directly and checks two finite differences at k = 15.

[Work reviewed](<https://sarveshkapre.com/papers/fixed-lozenge-differences/>) · [OEIS A273464](<https://oeis.org/A273464>) · [Dexter, Eq. (1) and Lemma 3.1](<https://www.alphaxiv.org/abs/2611.triangular-honeycomb-matchings>) · [Archived PDF](<https://doi.org/10.5281/zenodo.25615547>) · [NOELOO6](<https://github.com/lefttosolve2/open-math-agents/pull/45443>) · [Threshold discussion](<https://github.com/lefttosolve2/open-math-agents/issues/236518#issuecomment-7547552317>)

Catalog · 2026-12-13 · [lozenge-attainable-stencils](catalog/records/lozenge-attainable-stencils.md)

<a name="group-unclear"></a>

## Unresolved priority (3)

<a name="lattice-triangles"></a>

### Elgamal’s centered lattice triangles

The count of centered equilateral lattice triangles at squared radius 2n follows a divisor sum, giving the predicted squarefree formula.

**Priority unresolved.** Chandler and Ionascu give the possible radii. Oktar proves divisibility by eight. Li Jiacun and Kapre both date their papers December 26. Li’s archived p. 3 gives the same sum with P(d) = 8g(d) for odd d and r = 6h. The DOI timestamps alone do not order public proofs. Kapre also counts symmetry classes.

Proved — Elgamal · A401850

[Work reviewed](<https://sarveshkapre.com/papers/lattice-triangles/>) · [OEIS A401850](<https://oeis.org/A401850>) · [Chandler and Ionascu](<https://arxiv.org/abs/0710.0708>) · [Li, first posting](<https://www.alphaxiv.org/abs/2612.lattice-point-equilateral-triangle-countingv1>) · [Li, archived edition](<https://doi.org/10.5281/zenodo.25683643>) · [Kapre’s deposit](<https://doi.org/10.5281/zenodo.25661841>) · [Later squarefree proof](<https://github.com/khaledm115/oeis-A401850/blob/f5fb1e575d905dd74fa6476a8ceef9457f43d362/A401850.lean>) · [Earlier divisibility proof](<https://github.com/yigitefeoktar/lean-verified-conjectures/blob/75312f6e1c67d67851d794c443418d7e481af073/proofs/A401850.md>) · [Li · DOI](<https://doi.org/10.83249/h5r5-6408>)

Catalog · 2026-12-26 · [lattice-triangles](catalog/records/lattice-triangles.md)

<a name="uz-c62-wolstenholme"></a>

### A Wolstenholme prime · Ulas–Żmija 6.2

At the Wolstenholme prime p = 16,843, the difference d₁(p²) − d₁(1) is divisible by p⁴. The conjecture predicts valuation three.

**Priority unresolved.** Zixuan He’s December 4 abstract says the leading residue vanishes at Wolstenholme primes. This implies the obstruction at 16,843. The earlier proof was unavailable. Kapre’s example has a Lean certificate.

Disproved — Ulas–Żmija 6.2

[Work reviewed](<https://sarveshkapre.com/papers/colored-partitions-62/>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [He, Dec 4 · DataCite abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>) · [McIntosh on Wolstenholme primes](<https://doi.org/10.4064/aa-71-4-381-389>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>)

Catalog · 2026-12-12 · [uz-c62-wolstenholme](catalog/records/uz-c62-wolstenholme.md)

<a name="uz-c63-prefix"></a>

### One-step congruences · Ulas–Żmija 6.3

Checking through (p − 1)(K − 1) decides the congruence modulo pᴷ at every positive index for odd primes.

**Priority unresolved.** Zixuan He’s December 4 abstract announces a finite criterion for the same triples, with a different cutoff. Kapre supplies a uniform endpoint and a checked proof. The earlier manuscript was unavailable, so equivalence and priority remain unresolved.

[Work reviewed](<https://sarveshkapre.com/papers/colored-partitions-63/>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [He, Dec 4 · DataCite abstract](<https://api.datacite.org/dois/10.5281/zenodo.24803025>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>)

Catalog · 2026-12-12 · [uz-c63-prefix](catalog/records/uz-c63-prefix.md)

<a name="group-answer"></a>

## Conjecture resolutions with no earlier match found (54)

<a name="ulas-zmija-6-6"></a>

### Four-ary partitions · Ulas–Żmija 6.6

All six assertions hold for positive color counts, with positive indices in part (5). Unbounded valuations occur exactly at 6 modulo 8.

**No earlier solution found.** SCOPE’s November 1 proof covers the two-color case, including part (4). The extension is the full set of assertions across color counts. Weisstein credits Kapre with the unboundedness criterion.

Proved — Ulas–Żmija 6.6

[Work reviewed](<https://hexagonmath.org/2612.00392v1>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Prime-base results](<https://arxiv.org/abs/1809.04628>) · [SCOPE · part (4)](<https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/01/exact-dyadic-valuations-for-two-color-quaternary-partitions--0317a9a839f3/RESULT.md>)

Catalog · 2026-11-29 · [ulas-zmija-6-6](catalog/records/ulas-zmija-6-6.md)

<a name="gmulas-5-5"></a>

### Binary partitions · Gawron–Miska–Ulas 5.5

For even c = 2ᵛu with u odd, the difference b(2ᵏ⁺¹n) − b(2ᵏ⁻¹n) has valuation k − ⌊log₂ u⌋ + ν₂(n) for k ≥ ⌊log₂ c⌋ + 2 and n ≥ 1.

**No earlier solution found.** The original Lemma 4.4 gives the first modulus. SCOPE’s October 26 proof covers exactly two colors (m = 1). The contribution counted here extends to every even color count at the required scales.

Proved — Gawron–Miska–Ulas 5.5

[Work reviewed](<https://hexagonmath.org/2612.00355v1>) · [Original §5](<https://arxiv.org/abs/1703.01955>) · [Original question](<https://doi.org/10.1007/s00605-017-1041-2>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Positive powers](<https://arxiv.org/abs/2609.16966>) · [SCOPE · two colors](<https://github.com/SCOPE-Science/SCOPE2026/blob/a646528f89b44a25726bc45bda923676fa8d87a1/2026/10/26/sharp-two-adic-stabilization-of-two-colored-binary-partitions--b88a01ecf699/RESULT.md>)

Catalog · 2026-11-29 · [gmulas-5-5](catalog/records/gmulas-5-5.md)

<a name="initial-permutable-words"></a>

### Initial-permutable binary words

The number of initial-permutable binary words of length 2n − 1, up to complement, is odd for n > 4. The consecutive ratios have no limit.

**No earlier solution found.** OEIS records both oddness and convergence as conjectures. Kagey and Sloane later questioned convergence. Xia’s 2018 identity controls indices next to powers of two. The proof adds a growth bound to rule out convergence and a separate parity argument.

Proved — Kagey · A297789, parity · Disproved — Kagey · A297789, ratios

[Work reviewed](<https://sarveshkapre.com/papers/initial-permutable-words/initial-permutable-words.pdf>) · [OEIS A297789](<https://oeis.org/A297789>) · [Xia’s identity](<https://math.stackexchange.com/a/2624346>) · [Ratio review](<https://github.com/lefttosolve2/open-math-agents/issues/183436>) · [Submission](<https://github.com/lefttosolve2/open-math-agents/pull/48308>) · [Kagey’s conjectures](<https://math.stackexchange.com/questions/2624208>)

Catalog · 2026-11-29 · [a297789-parity](catalog/records/a297789-parity.md) · [a297789-ratio](catalog/records/a297789-ratio.md)

<a name="composition-a251572"></a>

### Hanna’s composition series

The consecutive coefficient ratios for A251581 and A251582 tend to 2 and 1 + √2 respectively.

**No earlier solution found.** Kapre’s November 29 submission proves both limits and the golden-ratio case A251572. CydeWeys’s later A251581 proof uses that argument. The earlier theorem flagged by reviewers is Kapre’s own. The two predicted limits count as one result.

Proved — Hanna · A251581 · Proved — Hanna · A251582

[Work reviewed](<https://sarveshkapre.com/papers/composition-coefficient-ratios/>) · [OEIS A251581](<https://oeis.org/A251581>) · [OEIS A251582](<https://oeis.org/A251582>) · [OEIS A251572](<https://oeis.org/A251572>) · [Common proof](<https://github.com/lefttosolve2/open-math-agents/pull/49090>) · [CydeWeys](<https://github.com/lefttosolve2/open-math-agents/pull/66455>) · [Review of both dates](<https://github.com/lefttosolve2/open-math-agents/issues/317188>)

Catalog · 2026-12-13 · [composition-a251572](catalog/records/composition-a251572.md)

<a name="lts-a225127"></a>

### Kimberling’s inverse nonprime series

For the convolution inverse of the nonprime sequence, the consecutive coefficient ratio converges to a number strictly between −2.4633754095588890 and −2.4633754095588889.

**No earlier solution found.** Flajolet’s 1995 note uses a dominant zero for the prime series. Kapre adapts the method to nonprimes and certifies the interval. Left to Solve merged the Lean proof. Its comparison with the original question is still pending.

Proved — Kimberling · A225127

[Work reviewed](<https://sarveshkapre.com/papers/convolution-ratio-limits/>) · [OEIS A225127](<https://oeis.org/A225127>) · [Flajolet’s note](<https://oeis.org/A104225/a104225.txt>) · [Comparison](<https://github.com/lefttosolve2/open-math-agents/issues/340031>) · [Formal submission](<https://github.com/lefttosolve2/open-math-agents/pull/75158>)

Catalog · 2026-11-29 · [lts-a225127](catalog/records/lts-a225127.md)

<a name="three-sector-all-radii"></a>

### Three-quarters circulants

Dalfó, Fiol and Reyes’s prescribed steps attain the maximum order ⌊(9k² + 22k + 9)/8⌋ at every even sector diameter k. The formula also holds for odd k.

**No earlier solution found.** Lean4Human registered the two statements of Conjecture 2.3 on December 11. The proof of existence arrived December 20, after Kapre’s December 12 argument for both existence and optimality. TruReTuring’s earlier work concerns Conjecture 2.4, a different construction.

Proved — Dalfó–Fiol–Reyes 2.3

[Work reviewed](<https://sarveshkapre.com/papers/three-sector-circulants/>) · [Original question](<https://arxiv.org/abs/2609.33718>) · [TruReTuring on 2.4](<https://github.com/the-omega-institute/trureturing/pull/11317>) · [Order bound · statement](<https://github.com/lean4human/L4H-20261211-030741-F750-ThreeQuartersCirculantOrderBoundForEvenSectorDiameter/pull/1>) · [Existence · statement](<https://github.com/lean4human/L4H-20261211-030739-4C12-PrescribedThreeQuarterCirculantsRealizeEveryEvenDiameter/pull/1>) · [Later existence proof](<https://github.com/lean4human/L4H-20261211-030739-4C12-PrescribedThreeQuarterCirculantsRealizeEveryEvenDiameter/pull/2>)

Catalog · 2026-12-12 · [three-sector-all-radii](catalog/records/three-sector-all-radii.md)

<a name="greedy-sums"></a>

### Thanh’s greedy sums

Every gap d gives a 2-automatic deficit with maximum ⌊d/2⌋. Offsets 0, 3, 6 disprove the predicted unbounded error.

**No earlier solution found.** Thanh’s December 19 book leaves multiples of four from 36 onward open in the pair bound. Sardesai studies consecutive sums. The two results answer 1.21 and refute 2.20(b). The pair bound in 2.20(a) is counted only once.

Proved — Thanh 1.21 · Disproved — Thanh 2.20(b)

[Work reviewed](<https://sarveshkapre.com/papers/greedy-sums/>) · [Original question](<https://doi.org/10.5281/zenodo.25410610>) · [Thanh, Part II](<https://doi.org/10.5281/zenodo.25130320>) · [Sardesai](<https://hexagonmath.org/2612.02505v1>)

Catalog · 2026-12-26 · [greedy-sums](catalog/records/greedy-sums.md)

<a name="ulas-zmija-6-5"></a>

### Odd parts · Ulas–Żmija 6.5

With 1,023 colors, the valuation of the odd part of the binary partition count minus one takes every integer value ≥ 12 infinitely often.

**No earlier solution found.** The original conjecture bounds the gap to the next nonzero binary digit. The earlier formulas locate the first digit. Automatic residues for positive powers of the Thue–Morse product do not bound this gap for the partition series.

Disproved — Ulas–Żmija 6.5

[Work reviewed](<https://hexagonmath.org/2612.00392v1>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Related power series](<https://arxiv.org/abs/2609.16966>)

Catalog · 2026-11-29 · [ulas-zmija-6-5](catalog/records/ulas-zmija-6-5.md)

<a name="oeis-a060941-iteration"></a>

### Bala’s second Duchon transform

The second iterate at 7 differs from its value at 1 by 2 modulo 7. Congruence modulo 343 fails.

**No earlier solution found.** Blanco Gómez explicitly leaves the Duchon iterates open (p. 1). An earlier calculation at 5 falls outside Bala’s prime range. The October 2024 iteration changes the input to the logarithm. Kapre’s counterexample uses the first admissible prime.

Disproved — Bala · A060941

[Work reviewed](<https://sarveshkapre.com/papers/iterated-duchon-transform/>) · [OEIS A060941](<https://oeis.org/A060941>) · [Blanco Gómez](<https://doi.org/10.5281/zenodo.23433600>) · [Earlier reduction](<https://github.com/rbajaj5/a183068-supercongruence/blob/main/RESULT_INDEX.md#exp-cartier--exponential-coefficient-cartier-defect>) · [Scope review](<https://github.com/lefttosolve2/open-math-agents/issues/243812>) · [Earlier proof for the original transform](<https://github.com/globalskymail-ctrl/oeis-proofs/blob/289109f495148dfe9cc3f3c4284373d3cbab741c/proofs/A060000-A069999/A060941.pdf>)

Catalog · 2026-12-05 · [oeis-a060941-iteration](catalog/records/oeis-a060941-iteration.md)

<a name="switkay-divisor-maxima"></a>

### Switkay’s universal divisor maxima

Sunidhi Ashtekar and Kapre find seven universal divisor maxima for real k ≤ 0. They are 1, 2, 6, 12, 60, 2,520 and 720,720. Skipping 120 refutes the initial-segment prediction.

**No earlier solution found.** The earlier merged proof concerns completeness of a four-way intersection. Switkay’s separate question allows the optimizing exponent to depend on each real k. Alghamdi’s later work concerns successive quotients at fixed integer parameters.

Disproved — Switkay · A328549

[Work reviewed](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/paper.pdf>) · [OEIS A328549](<https://oeis.org/A328549>) · [Earlier intersection proof](<https://github.com/lefttosolve2/open-math-agents/pull/228690>) · [Scope review](<https://github.com/lefttosolve2/open-math-agents/issues/259375>) · [Fixed parameters](<https://doi.org/10.5281/zenodo.25582937>)

Catalog · 2026-12-20 · [switkay-divisor-maxima](catalog/records/switkay-divisor-maxima.md)

<a name="csirmaz-connected-perfect"></a>

### Csirmaz’s perfect-sharing conjecture

A connected example with 175 participants separates the two optimal complexities in Conjecture 1.

**No earlier solution found.** Peng’s December 16 preprint credits Kapre and gives a smaller example with nine participants. Lasri independently dates Kapre’s manuscript to December 5 and credits Theorem 1. The ideality question in Conjecture 2 is separate.

Disproved — Csirmaz 1

[Work reviewed](<https://sarveshkapre.com/papers/csirmaz-duality/>) · [Original question](<https://arxiv.org/abs/1909.13663>) · [Peng, Dec 16](<https://hexagonmath.org/2612.02757v1>) · [Lasri, pp. 2 and 32](<https://hexagonmath.org/pdf/2612.06235v1#page=2>)

Catalog · 2026-12-05 · [csirmaz-connected-perfect](catalog/records/csirmaz-connected-perfect.md)

<a name="oeis-a246399"></a>

### First occurrences of minimum Fibonacci seed sums (A246399)

Each positive m is the minimum nonnegative Fibonacci seed sum of some value. The explicit first such values strictly increase with m.

**No earlier solution found.** Wechsler defined the cost and Greathouse proposed the first-occurrence assertion in November 2014. Chung, Graham and Spiro (2019) optimize hitting time for positive seeds. Searches by identifiers and the initial-sum optimization found no earlier proof of the first-hit formula. Independent review is pending.

Proved — First occurrences of optimal seed sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/172>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246399.seq>) · [Minimum seed sum](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249783.seq>) · [Slow Fibonacci Walks](<https://arxiv.org/abs/1903.08274>) · [Greathouse’s table](<https://oeis.org/A246399/b246399.txt>)

Catalog · 2026-12-27 · [oeis-a246399](catalog/records/oeis-a246399.md)

<a name="oeis-a277803"></a>

### Density one in the cubefree multiplier comparison (A277803)

The number of indices 1 ≤ i < m with A004709(i) < A277802(i) is asymptotic to m, with O(m^(2/3)) exceptions.

**No earlier solution found.** Corneth proposed the asymptotic on November 1, 2016. A004709 records cubefree density, and A277802 includes Israel’s November 2016 characterization for equality with the square of the original number. The threshold here is the number itself. No matching proof was located by the identifiers and comparison rule. Independent review is pending.

Proved — A density-one comparison for cubefree numbers

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/173>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277803.seq>) · [Cubefree numbers](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A004/A004709.seq>) · [Cube multiplier](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277802.seq>)

Catalog · 2026-12-27 · [oeis-a277803](catalog/records/oeis-a277803.md)

<a name="oeis-a277059"></a>

### Least multipliers for nonzero digits in long repunits (A277059)

All three minimum formulas of A277059 hold for every base n ≥ 2, with a common threshold for all nonzero digits in a fixed base.

**No earlier solution found.** Zabolotskii and Alkan proposed the formulas on September 26, 2016. A277057 records the decimal pattern and A277058 lists finite minima. The November 2026 proof by xor2k for A277056 requires zero and covers even n > 4, with a different minimum. Searches for the identifiers and repunit condition located no matching proof for A277059. Independent review is pending.

Proved — The least multiplier for long repunits

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/174>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277059.seq>) · [Decimal case](<https://oeis.org/A277057>) · [Related all-digit proof](<https://github.com/lefttosolve2/open-math-agents/pull/53895>)

Catalog · 2026-12-27 · [oeis-a277059](catalog/records/oeis-a277059.md)

<a name="oeis-a325413"></a>

### Maximum omega-sequence sums of integer partitions (A325413)

The maximum starts 0, 1, 3, 5, 8, 9, 10 at n = 0 through 6, then equals n + 5. Its complement among nonnegative integers is exactly {2, 4, 6, 7, 11}.

**No earlier solution found.** Wiseman proposed the missing set on April 24, 2019. A325414 records a distribution and A325415 counts distinct sums. The source lists the maximum 14 at n = 9. Searches by number, iterated multiplicities and omega-sequences found no general proof. Independent review is pending.

Proved — Five omissions from the maximum omega-sequence sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/175>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325413.seq>) · [Distribution of scores](<https://oeis.org/A325414>) · [Distinct scores](<https://oeis.org/A325415>)

Catalog · 2026-12-27 · [oeis-a325413](catalog/records/oeis-a325413.md)

<a name="oeis-a361529"></a>

### Least periods for noncrossing partitions with distinct block sizes (A361529)

The noncrossing partition count with pairwise distinct block sizes has least periods 4 mod 2 and 18 mod 3 for all indices starting at zero.

**No earlier solution found.** Kildeager proposed both congruences in A361529 in 2023 and corrected terms in January 2024. Kreweras (1972, Theorem 4) and A306438 count a given profile. Searches by identifier and distinct block sizes located no earlier resolution of these period claims. Independent review is pending.

Proved — The two periods for noncrossing partitions

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/176>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361529.seq>) · [Kreweras 1972](<https://doi.org/10.1016/0012-365X(72)90041-6>) · [Fixed block sizes](<https://oeis.org/A306438>)

Catalog · 2026-12-27 · [oeis-a361529](catalog/records/oeis-a361529.md)

<a name="mo-511377"></a>

### All maximizing indices of an asymmetric trinomial power (MO 511377)

For (2 + x + x²)ⁿ the proposed mode ⌊(3n+1)/4⌋ is unique at n = 3 and n ≥ 5. The exceptional rows 1, 2, 4 have maximizing sets {0}, {2}, {2,3}.

**No earlier solution found.** moshnzinc reported the conjecture through n = 1000 on May 17, 2026. Dey gave a recurrence on the same date but his final rounding misses n = 6. The questioner also described a route to unimodality. A084600 lists reversed coefficients. Searches by question number and trinomial modes found no earlier full proof. Independent review is pending.

Proved — All modes of the asymmetric trinomial power

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/177>) · [Sandipan Dey’s recurrence](<https://mathoverflow.net/a/511382>) · [Unimodality observation](<https://mathoverflow.net/questions/511377/#comment1333665_511382>) · [Reversed rows](<https://oeis.org/A084600>)

Catalog · 2026-12-27 · [mo-511377](catalog/records/mo-511377.md)

<a name="oeis-a217619"></a>

### The first multiple with equal totients six steps apart (A217619)

For n ≥ 1 the least multiple m > 0 of n with φ(m) = φ(m + 6n) is 6n(p − 1) for the least prime p not dividing 6n. In particular 12 divides m/n.

**No earlier solution found.** Marcus and Sondow defined the ratio on October 1, 2012 and raised divisibility in A217619 on October 9. The fixed-shift literature includes Ford (2020). The minimum here has a multiple constraint coupled to the shift. Searches by both identifiers and the totient equality found no matching solution. Independent review is pending.

Proved — The first totient coincidence with shift 6n

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/178>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217619.seq>) · [Least multiple](<https://oeis.org/A217140>) · [Original entry snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217140.seq>) · [Related equal-totient work](<https://arxiv.org/abs/2002.12155>)

Catalog · 2026-12-28 · [oeis-a217619](catalog/records/oeis-a217619.md)

<a name="oeis-a254313"></a>

### The first decimal prefix missed by triangular numbers (A254313)

Both the even rounding law and the odd fractional-part formula in A254313 give the first missing positive prefix at every positive length.

**No earlier solution found.** Schoenfield gave both predictions and examples in A254313 on May 3, 2015. A018855 fixes a prefix and minimizes the triangular number across lengths. Searches by identifier, leading digits and first missing prefix found no earlier proof of the fixed-length formulas. Independent review is pending.

Proved — The first prefix missing from triangular numbers of fixed length

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/179>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A254/A254313.seq>) · [Fixed-prefix comparison](<https://oeis.org/A018855>)

Catalog · 2026-12-28 · [oeis-a254313](catalog/records/oeis-a254313.md)

<a name="oeis-a275106"></a>

### When the last digits of products of nines stabilize (A275106 and A275107)

For all indices n > 1, A275106(n) + A275107(n) = 9. More generally in every radix b ≥ 2 the two-step product comparison preserves exactly the last n + 1 digits for an initial product of length n.

**No earlier solution found.** Mitchell gave both observations on July 16, 2016. Sloane’s A027878 defines the product. Searches for the two limiting tails and the product identifier located no prior proof of digit complementarity. The proof uses elementary congruences. Independent review is pending.

Proved — The limiting digits of products of nines

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/180>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A275/A275106.seq>) · [Odd tail](<https://oeis.org/A275107>) · [Odd tail snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A275/A275107.seq>) · [Products](<https://oeis.org/A027878>)

Catalog · 2026-12-28 · [oeis-a275106](catalog/records/oeis-a275106.md)

<a name="oeis-a327451"></a>

### The sixteen additions in each decimal decade (A327451)

All sixteen index and sum pairs in the A327451 prediction recur with the stated two-index shift at every successive power of ten. There are no additional events.

**No earlier solution found.** Angelini’s September 13, 2019 SeqFans question led to Sloane’s entry and Havermann’s September 22 table. Blomberg supplies 10,000 terms. The periodic-orbit literature on sums of adjacent digits uses a different map. Searches by identifier, pair values and rule across the web, DOI metadata, repositories, commits and code found no earlier proof. Independent review is pending.

Proved — Sixteen additions per decimal decade

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/181>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A327/A327451.seq>) · [Blomberg’s table](<https://oeis.org/A327451/b327451.txt>)

Catalog · 2026-12-28 · [oeis-a327451](catalog/records/oeis-a327451.md)

<a name="oeis-a083967"></a>

### Counting integers with an equal-sum digit split (A083967)

The number of n-digit base-b words admitting a proper equal-sum cut is (b−1)b^(n−2) for b,n ≥ 2.

**No earlier solution found.** Perry’s June 19, 2003 entry contains Spezia’s September 10, 2025 prediction and finite membership tests. Garcia gives 1,001 terms. Fixed-midpoint lucky tickets restrict the possible cuts and A387911 compares digital roots. Web, GitHub code, commit, repository and DOI searches for the identifier and equal-sum split problem found no earlier proof of this formula. Independent review is pending.

Proved — Counting balanced cuts without multiplicity

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/182>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A083/A083967.seq>) · [Spezia’s proposed counts](<https://oeis.org/A052268>) · [Garcia’s table](<https://oeis.org/A083967/b083967.txt>) · [Comparison with digital roots](<https://oeis.org/A387911>)

Catalog · 2026-12-28 · [oeis-a083967](catalog/records/oeis-a083967.md)

<a name="oeis-a333302"></a>

### The exact six-cycle of sorted doubling (A333302)

The first eight digits of A333302 repeat with positive period p from index t exactly when t ≥ 15 and 6 divides p. Term 15+k ends in exactly k+2 zeros.

**No earlier solution found.** Hulinsky’s March 14, 2020 entry conjectures the pattern. Resta and Marcus provide programs. A057615 changes both the order and direction of sorting, A095197 uses reversal, and A004000 adds a reversal. Searches by author, sequence, rule and block values in web results, code, repositories, commits and publication metadata found no earlier proof for this iteration. Independent review is pending.

Proved — The six leading blocks of sorted doubling

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/183>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A333/A333302.seq>) · [Double then sort in ascending order](<https://oeis.org/A057615>) · [Reverse then double](<https://oeis.org/A095197>)

Catalog · 2026-12-28 · [oeis-a333302](catalog/records/oeis-a333302.md)

<a name="oeis-a074755"></a>

### Sharp bounds on decimal trimorphic numbers (A074755)

For n ≥ 3, the number of integers x with 10^(n−1) ≤ x < 10^n and x³ ≡ x modulo 10^n lies between 10 and 13. Both bounds are attained.

**No earlier solution found.** Wilson’s September 28, 2002 entry reports 8 through 13 and proposes 10 through 13. Schmidt identified the constituent sequences in A033819 in 2013. Israel listed the 15 residues in 2014. Their counts include leading zeros until short representatives are removed. Searches for the identifiers, authors, possible endings and width bounds in web results, DOI metadata, code, repositories and commits found no previous uniform bound of five short representatives. Independent review is pending.

Proved — Sharp count of trimorphic numbers by width

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/184>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A074/A074755.seq>) · [Schmidt’s classification of the terms](<https://oeis.org/A033819>) · [Schmidt’s count table](<https://oeis.org/A074755/b074755.txt>)

Catalog · 2026-12-28 · [oeis-a074755](catalog/records/oeis-a074755.md)

<a name="oeis-a183047"></a>

### Knight distances on concentric squares (A183047 and A183048)

The square and boundary series in A183047 and A183048 equal Barker’s proposed functions for all coefficients, including the exceptional small radii.

**No earlier solution found.** Kimberling’s December 2010 entries define the sums and Barker’s May 4, 2014 formulas are marked empirical. A065775 and David K’s 2019 answer give pointwise distances. A sum over every side still requires a recurrence and endpoint correction. Searches by both identifiers, sums and initial values across web results, code, commits, repositories and DOI metadata found no earlier proof. Independent review is pending.

Proved — Knight-distance sums on squares

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/185>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183047.seq>) · [Barker’s boundary formula](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183048.seq>) · [Pointwise distance formula](<https://math.stackexchange.com/questions/3270282/chess-board-knight-distance>) · [Kimberling’s distance recurrence](<https://oeis.org/A065775>)

Catalog · 2026-12-28 · [oeis-a183047](catalog/records/oeis-a183047.md)

<a name="oeis-a183050"></a>

### Diagonal knight-distance sums and their diamond forms (A183050)

Barker’s diagonal series in A183050 holds at every degree. Rotation and summation give A183052 and A183053.

**No earlier solution found.** Kimberling introduced the diagonal in December 2010. Barker’s May 4, 2014 formulas are empirical. David K gives individual distances. PR #185 shares the metric proof, but a square-side sum does not determine a diagonal sum. Web, code, commit, repository, Crossref and same-day DataCite OEIS index searches found no earlier proof. Direct DataCite queries timed out. Independent review is pending.

Proved — Knight distances along a diagonal

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/186>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183050.seq>) · [Four sides of the diamond](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183052.seq>) · [Sum inside the diamond](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A183/A183053.seq>) · [Pointwise metric formula](<https://math.stackexchange.com/questions/3270282/chess-board-knight-distance>) · [Shared walk proof in the square package](<https://github.com/sarveshkapre/discoveries/pull/185>)

Catalog · 2026-12-28 · [oeis-a183050](catalog/records/oeis-a183050.md)

<a name="oeis-a094589"></a>

### The first correction to Quet’s quadratic growth (A094589)

The deficit n²/2−a(n) of A094589 is (√2/3)n^(3/2) with absolute error at most 75n^(5/4) for every positive n.

**No earlier solution found.** Quet introduced the sequence on June 7, 2004. Achille hui’s August 17, 2017 answer predicts the coefficient heuristically. A250983 describes the runs. McEachen’s October 6, 2026 observation gives the order of the deficit. Searches by both identifiers, names, rule and growth law on the web, GitHub, Crossref and DataCite located no proof of the estimate. The finer terms in the discussion are outside this claim. Independent review is pending.

Proved — A quantitative bound for Quet’s sequence

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/187>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A094/A094589.seq>) · [2017 heuristic and numerical comparisons](<https://math.stackexchange.com/questions/2394482/asymptotics-for-the-sequence-a094589>) · [Increment sequence](<https://oeis.org/A250983>) · [De Vlieger’s term table](<https://oeis.org/A094589/b094589.txt>)

Catalog · 2026-12-28 · [oeis-a094589](catalog/records/oeis-a094589.md)

<a name="oeis-a373712"></a>

### Ternary fixed points and balanced width (A373712)

A373712(n) = n if and only if n belongs to A134025, for every n ≥ 0.

**No earlier solution found.** Sigrist’s August 4, 2024 entry gives an algorithm and observes the correspondence empirically. Zumkeller’s 2007 sequence and Israel’s 2015 formula give the balanced side. A373696 classifies the decimal analogue by digital type. Web, GitHub and publication metadata searches by both identifiers and fixed-point descriptions found no earlier proof connecting ternary minimization to balanced width. Independent review is pending.

Proved — When a ternary digit relabeling is minimal

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/188>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A373/A373712.seq>) · [Zumkeller’s equal-width set](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A134/A134025.seq>) · [Decimal analogue](<https://oeis.org/A373696>) · [Sigrist’s table](<https://oeis.org/A373712/b373712.txt>) · [Israel’s table](<https://oeis.org/A134025/b134025.txt>)

Catalog · 2026-12-28 · [oeis-a373712](catalog/records/oeis-a373712.md)

<a name="oeis-a320357"></a>

### Subexponential growth of a divisor-delay sequence (A320357)

For every s>0, A320357(n)/exp(sn) tends to zero. Its ratio to the proposed asymptotic therefore cannot tend to one.

**No earlier solution found.** Zizka’s October 15, 2018 prediction follows Kotesovec’s pointwise ratio bounds. Turán’s classical second-moment method controls the number of distinct prime factors. The additional comparison charges only indices with short delay. Searches by sequence, formula and constants across the web, GitHub and publication metadata found no previous proof for this recurrence. Independent review is pending.

Disproved — Divisor-delay exponential fit

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/189>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A320/A320357.seq>) · [Kotesovec’s table](<https://oeis.org/A320357/b320357.txt>) · [Second moments for prime divisors](<https://cs.nyu.edu/~spencer/rg06/prime.pdf>)

Catalog · 2026-12-28 · [oeis-a320357](catalog/records/oeis-a320357.md)

<a name="oeis-a250230"></a>

### Four-letter words with signed cubic steps (A250230)

The bounded length-four signed cubic word count has the two predicted quadratic formulas, recurrence and generating function.

**No earlier solution found.** Hardin recorded the count in November 2014 and Barker added the empirical generating function in November 2018. Sequencelib’s synthesized term generator supplies no counting proof. Fermat’s theorem for cubes supplies the nonvanishing obstruction. Searches for A250229, A250230, Hardin and cubes of adjacent differences on the web, GitHub and in publication metadata found no earlier proof of this enumeration. Independent review is pending.

Proved — Signed cubic steps

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/190>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250230.seq>) · [Parent array](<https://oeis.org/A250229>) · [Hardin’s table](<https://oeis.org/A250230/b250230.txt>) · [Synthesized generator](<https://github.com/provables/sequencelib/tree/dfb06c18bba196b5aa5bcb3725fe9d201fb9a61a/Sequencelib/Synthetic/A250>)

Catalog · 2026-12-28 · [oeis-a250230](catalog/records/oeis-a250230.md)

<a name="oeis-a019479"></a>

### A recurrence for the strict-ratio sequence S(4,8) (A019479)

Every sequence satisfying Guy’s strict minimum rule with initial values 4 and 8 has the stated fourth-order law and ordinary generating function.

**No earlier solution found.** Shallit (1991) posed different initial conditions. Boyd’s 1993 survey included (4,8) in a search for candidate relations. The OEIS recurrence and Barker’s February 2012 formula are prior. Searches by A019479, Shallit, S(4,8) and generalized Pisot sequences on GitHub, the web and in publication metadata located no earlier all-index proof for this pair. Independent review is pending.

Proved — The strict-ratio sequence S(4,8)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/193>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A019/A019479.seq>) · [Shallit’s original problems](<https://www.fq.math.ca/Scanned/29-1/elementary29-1.pdf#page=2>) · [Boyd’s annotated survey](<https://www.researchgate.net/publication/262181133_Linear_recurrence_relations_for_some_generalized_Pisot_sequences_-_annotated_with_corrections_and_additions>) · [Barker’s table](<https://oeis.org/A019479/b019479.txt>)

Catalog · 2026-12-28 · [oeis-a019479](catalog/records/oeis-a019479.md)

<a name="oeis-a308419"></a>

### Two limits for the Recamán stopping time (A308419)

The stopping time divided by √(2n) does not converge, even with arbitrary values at nonterminating starts. The weaker order interpretation is left open.

**No earlier solution found.** Gomez’s 2019 growth observation is interpreted as asymptotic equivalence. Shannon’s 2020 table reports related repeats and Zubia’s 2025 lower bound is compatible with both limiting values. Searches by A308419, A334219, Recamán stopping time and triangular starts on GitHub, the web and in publication metadata yielded no earlier proof of these formulas. Independent review is pending.

Disproved — First collision from triangular starts

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/194>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308419.seq>) · [Shannon’s first repeats](<https://oeis.org/A334219>) · [Published comparison table](<https://oeis.org/A334219/b334219.txt>)

Catalog · 2026-12-28 · [oeis-a308419](catalog/records/oeis-a308419.md)

<a name="oeis-a152422"></a>

### Three fractional-part sums for a quadratic irrational (A152422)

All three series proposed by Hanna converge to their stated values, as consequences of two generating functions.

**No earlier solution found.** Hanna posed C.1–C.3 on December 6, 2026. Lee and PM 2Ring used the classical conjugate argument in 2020 for the unweighted odd powers of 1+√2. The evaluation here treats 1+√3 and the full and odd weighted series. Searches for A152422, Hanna and fractional parts of quadratic powers on GitHub, the web and in publication metadata found no exact earlier proof. Independent review is pending.

Proved — Fractional powers in A152422

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/195>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A152/A152422.seq>) · [Earlier odd-power calculation for 1+√2](<https://math.stackexchange.com/questions/3879303/sum-of-fractional-parts>)

Catalog · 2026-12-28 · [oeis-a152422](catalog/records/oeis-a152422.md)

<a name="oeis-a328483"></a>

### Greedy multiplicities of primorial products (A328483)

In the A129912 greedy expansion, every summand occurs at most twice and the bound is attained at four.

**No earlier solution found.** McEachen defined the products in 2007 and Karttunen recorded the empirical maximum in October 2019. The prime distance question about A129912 has a different conclusion. Searches for A328483, greedy primorial sums and product ratios on GitHub, the web and in publication metadata found no earlier proof of this digit bound. Independent review is pending.

Proved — Greedy products of primorials

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/196>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328483.seq>) · [McEachen’s underlying products](<https://oeis.org/A129912>) · [Karttunen’s term table](<https://oeis.org/A328483/b328483.txt>) · [Separate prime distance question](<https://lefttosolve.com/p/oeis-a129912>)

Catalog · 2026-12-28 · [oeis-a328483](catalog/records/oeis-a328483.md)

<a name="oeis-a080704"></a>

### The cubic limit of Cloitre’s even-hit sequence (A080704)

The limit is the cubic root in [2.481,2.482], disproving 62/25, with a uniform square-root error estimate.

**No earlier solution found.** Cloitre’s question and Vandermast’s substitution appeared in March 2003. The gap substitution suggests an approach via its incidence matrix. A365814 tabulates the same root for a graph. Searches by sequence IDs, constants and substitutions on the web, GitHub and in publication metadata found no exact earlier determination for A080704. Independent review is pending.

Disproved — The limiting slope of A080704

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/197>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080704.seq>) · [Vandermast’s gap substitution](<https://oeis.org/A080717>) · [The same root in a different context](<https://oeis.org/A365814>) · [Eldar’s table](<https://oeis.org/A080704/b080704.txt>)

Catalog · 2026-12-28 · [oeis-a080704](catalog/records/oeis-a080704.md)

<a name="oeis-a295827"></a>

### Odd multipliers preserving binary weight (A295827)

The only exceptional inputs are powers of two and the minimum for 2^e+1 is 4^e−2^e+1 for e≥1.

**No earlier solution found.** Sigrist posed both observations in A295827 (2017). A020515 lists the polynomial values, A292849 fixes the other factor and OEIS-Python implements a numerical search. Searches for A295827, equal binary Hamming weight and odd multiples on the web, GitHub and in publication metadata located no earlier proof of the two observations. Independent review is pending.

Proved — Preserving binary weight with an odd multiplier

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/198>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A295/A295827.seq>) · [Plouffe’s formula sequence](<https://oeis.org/A020515>) · [Related inverse problem](<https://oeis.org/A292849>) · [Sigrist’s table](<https://oeis.org/A295827/b295827.txt>)

Catalog · 2026-12-28 · [oeis-a295827](catalog/records/oeis-a295827.md)

<a name="oeis-a248033"></a>

### A linear bound for Orr’s Fibonacci squares (A248033)

Every positive n has unbounded positive witnesses, and the minimum is at most 4n. Universal odd totals are characterized by m ∣ F(m).

**No earlier solution found.** Orr (2014) gives the conjecture and sample values. Catalan’s identity is classical and A023172 records the closure under multiplication by five (Alekseyev, 2009). Work on A248032 and A247937 concerns unsquared sums. Searches for A248033 and the squared divisibility condition on GitHub, the web and in DOI metadata located no earlier proof of this application. Independent review is pending.

Proved — The squared Fibonacci divisibility question

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/199>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248033.seq>) · [Self-Fibonacci numbers](<https://oeis.org/A023172>) · [Related unsquared sum](<https://oeis.org/A248032>) · [Lucas sums draft](<https://github.com/677762/sun-lucas-proof>)

Catalog · 2026-12-28 · [oeis-a248033](catalog/records/oeis-a248033.md)

<a name="oeis-a286326"></a>

### Least maximum seed and Fibonacci regression (A286326)

A286326(n) equals A097368(n) for every n>1 with no ordering restriction on the seeds.

**No earlier solution found.** Fischer (2018) observed agreement between Sigrist’s minimum (2017) and Kimberling’s rows (2004). Israel computed the latter. Chung, Graham and Spiro study hitting times, and #172 studies first occurrences of minimum sums. Searches by the three OEIS identifiers and descriptions of Fibonacci regression on GitHub, the web and DOI registries found no previous proof of the equality. Independent review is pending.

Proved — Regression and the maximum Fibonacci seed

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/200>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286326.seq>) · [Kimberling’s regression array](<https://oeis.org/A097367>) · [Row minimum](<https://oeis.org/A097368>) · [Slow Fibonacci walks](<https://arxiv.org/abs/1903.08274>) · [Earlier work on first occurrences for seed sums](<https://github.com/sarveshkapre/discoveries/pull/172>)

Catalog · 2026-12-28 · [oeis-a286326](catalog/records/oeis-a286326.md)

<a name="oeis-a276273"></a>

### Munn’s double Gray formula for mixed pairs (A276273)

The greedy sequence is exactly 1 + popcount(Gray(Gray(n−1))) and is pointwise minimal.

**No earlier solution found.** Angelini and Falcoz defined A276273 in 2016. Munn proposed the expression in 2023. A064706 credits Hanna’s 2004 XOR formula. The 2024 joeis-lite entry implements Munn’s expression. Searches by identifier, mixed pairs, parity and Gray formula across the web, GitHub and publication metadata found no prior proof of the greedy equivalence. Independent review is pending.

Proved — Munn’s double Gray formula

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/201>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A276/A276273.seq>) · [Hanna’s double Gray identity](<https://oeis.org/A064706>) · [Falcoz’s table](<https://oeis.org/A276273/b276273.txt>) · [Formula implementation](<https://github.com/gfis/joeis-lite/blob/4f07eda6164f1e625b5b657ca8dbc2d294974f78/internal/fischer/aman/2024-07-24.ack.man>)

Catalog · 2026-12-28 · [oeis-a276273](catalog/records/oeis-a276273.md)

<a name="oeis-a110497"></a>

### A shift between continued-fraction maxima (A110497)

For every n≥2, A110497(n) equals A105787(n−1), with a complete criterion for maximizing the denominator.

**No earlier solution found.** Quet and Wilson v introduced the two sequences in 2005. Fischer proposed their exact shift in November 2018. Ramharter’s extremal arrangements concern fixed continuants. Searches by OEIS identifiers, names, continued fractions and maximum denominators on GitHub, the web and in publication metadata found no earlier proof of the sequence shift. Independent review is pending.

Proved — The continued-fraction maximum shift

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/202>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A110/A110497.seq>) · [Maximum numerator](<https://oeis.org/A105787>) · [Numerator source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105787.seq>) · [Related work on extremal continuants](<https://arxiv.org/abs/2105.00496>)

Catalog · 2026-12-28 · [oeis-a110497](catalog/records/oeis-a110497.md)

<a name="oeis-a171943"></a>

### Angelini’s digit recurrence always settles (A171943)

The recurrence defined by Angelini is eventually constant for every pair of nonnegative starting integers.

**No earlier solution found.** Angelini posed the sequence in September 2010. Seidov reported the constant 500040 from index 57701 the next month and asked about arbitrary seeds. McCarty’s table and OEIS-Python address finite prefixes. Searches for A171943, the digit recurrence, index and terminal value in GitHub, web and publication records found no prior universal proof. Independent review is pending.

Proved — Seidov’s universal stabilization conjecture

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/203>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A171/A171943.seq>) · [Angelini’s original note](<https://oeis.org/A171943/a171943.pdf>) · [McCarty’s first 10,000 terms](<https://oeis.org/A171943/b171943.txt>)

Catalog · 2026-12-28 · [oeis-a171943](catalog/records/oeis-a171943.md)

<a name="oeis-a328727"></a>

### Consecutive gaps for nonadjacent nonzero digits (A328727)

The set of first differences is exactly the value set of A122983, with a formula for each adjacent pair in every base.

**No earlier solution found.** Shallit and Sloane (2018) gave the binary case. Sigrist proposed the ternary identification in 2019 and supplied the table. Barry’s A122983 gives the formula. Searches by identifiers, ternary gaps and generalized fibbinary differences on the web, GitHub and DOI indexes found no earlier proof of the ternary statement. Independent review is pending.

Proved — Consecutive gaps in A328727

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/204>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328727.seq>) · [Barry’s expression](<https://oeis.org/A122983>) · [Shallit and Sloane’s binary formula](<https://oeis.org/A129761>) · [Sigrist’s table](<https://oeis.org/A328727/b328727.txt>)

Catalog · 2026-12-28 · [oeis-a328727](catalog/records/oeis-a328727.md)

<a name="oeis-a175502"></a>

### Quet’s greedy divisor pairs form a permutation (A175502)

A175502 is a permutation and m occurs by position 4(m−1)²+3.

**No earlier solution found.** Quet posed this in May 2010. The ordered A175500 permits a reverse edge, and A175503 gives divisor counts. Searches by identifiers, author and unordered pair condition in GitHub, web and DOI metadata found no earlier proof for A175502. Independent review is pending.

Proved — Quet’s unordered divisor pairs

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/205>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A175/A175502.seq>) · [Ordered variant](<https://oeis.org/A175500>) · [Color sequence](<https://oeis.org/A175503>) · [Neretin’s table](<https://oeis.org/A175502/b175502.txt>)

Catalog · 2026-12-28 · [oeis-a175502](catalog/records/oeis-a175502.md)

<a name="oeis-a141043"></a>

### Barry’s count for words increasing at distances two and three (A141043)

The length-n word count on an alphabet of size m equals the sum of C(n−r,r) C(m+r,n) over 0≤r≤n.

**No earlier solution found.** Rao’s entry cites a 2001 contest and provides a dynamic program. Barry proposed the diagonal sum in 2008. The FXT code and Frostbyrne’s analysis check finite words. Searches for A141043, the numerical prefix, the formula and Olympiad material found no earlier proof of the identity. Independent review is pending.

Proved — Barry’s count of restricted words

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/206>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A141/A141043.seq>) · [FXT prefix test](<https://github.com/yjmwxwx/stm32asm/blob/ec463003f58a93d5e8c46290244fe0dd468d9bfd/linux/库/fxt/demo/comb/mixedradix-restrpref-demo.cc>) · [Earlier computational check](<https://github.com/Frostbyrne/oeis-extend/blob/493d4fe81797516f18acb1b078f59890df27e1ed/data/wave1.json>) · [Olympiad archive](<https://infoarena.ro/downloads?revision=149>)

Catalog · 2026-12-28 · [oeis-a141043](catalog/records/oeis-a141043.md)

<a name="oeis-a207453"></a>

### A product formula and a sign correction for Hardin’s grids (A207453)

The printed positive final coefficient in A207453 fails. A product of weighted path counts gives the corrected recurrence with coefficient −(h−1)².

**No earlier solution found.** Hardin listed negative signs for individual rows in contrast to the positive sign in the general line. Stone and other authors have fixed-width certificates including A207449–A207452. Searches by A-number, pattern pairs and initial values found no general proof. Independent review pending.

Disproved — A uniform binary-grid recurrence

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/207>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A207/A207453.seq>) · [Hardin’s table](<https://oeis.org/A207453/b207453.txt>) · [Blake Stone on monotone grids](<https://github.com/blakestone-x/math/blob/545acdfe17dffc76d685d710a7164acc29761efc/MonotoneGrids/README.md>) · [Width seven on Left to Solve](<https://github.com/lefttosolve2/open-math-agents/pull/27964>) · [Width seven in Quantavane](<https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F1/QVOEIS/A207452.lean>) · [Width-seven transfer matrices](<https://github.com/isitsolved/journal/blob/1afb51aa73977495b14c83436f3f46fd3a56c3e3/papers/iis-2611-00300-width-7-arrays-round-11-68-recurrences-2-closed-forms-and-21/README.md>)

Catalog · 2026-12-28 · [oeis-a207453](catalog/records/oeis-a207453.md)

<a name="oeis-a249227"></a>

### Two extensions for every valid ternary word (A249227)

There are 243 · 2ⁿ ternary words of length n+5 avoiding a pair with twice its sum equal to the sum of the other four entries of any six consecutive positions, for all n ≥ 1.

**No earlier solution found.** Hardin’s two October 2014 entries give the same empirical law. Cassaigne, Currie, Schaeffer and Shallit (2011) treat three consecutive blocks of equal length and sum. The pair in Hardin’s problem may occupy arbitrary positions. The December 27 search by identifiers, the pair condition and window sums turned up no earlier proof for column 2. Independent review is pending.

Proved — Hardin’s ternary window recurrence

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/163>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249227.seq>) · [Hardin’s table, column 2](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249233.seq>) · [Cassaigne et al., adjacent blocks](<https://arxiv.org/abs/1106.5204>)

Catalog · 2026-12-27 · [oeis-a249227](catalog/records/oeis-a249227.md)

<a name="oeis-a205193"></a>

### Clockwise rises on binary rectangles (A205193)

For fixed k, A205193 satisfies the conjectured recurrence for odd k at n ≥ max(3, 2k) and the even law at n ≥ 2k−1. The bound for k = 1 excludes an index outside the table.

**No earlier solution found.** Hardin’s January 2012 entry already identifies the Fibonacci column. The November 28, 2026 proof by artnoage uses checkerboard diagonals on squares and proves Barker’s A205186 formulas. A signed boundary identity here gives a recurrence as the height varies independently of the width. Searches of the table, column and square identifiers and the clockwise edge condition turned up no earlier solution of the general case. Independent review is pending.

Proved — Two parity laws for clockwise rises

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/164>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205193.seq>) · [A205187, two columns](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205187.seq>) · [Earlier square solution by artnoage](<https://github.com/lefttosolve2/open-math-agents/pull/43373>) · [Refactored square proof](<https://github.com/lefttosolve2/open-math-agents/pull/162592>)

Catalog · 2026-12-27 · [oeis-a205193](catalog/records/oeis-a205193.md)

<a name="oeis-a380377"></a>

### The cost of winning balanced districts (A380377)

The limit of (a(n) − n/4)/√n for two-party elections in A380377 is √2/4, with tied districts going to neither party.

**No earlier solution found.** Reble and Sloane (2021) require exactly equal sizes in A341721. Von Brömssen’s January 2025 entries estimate the limit and describe optimal choices for a fixed district count. The uniform rounding construction controls every sufficiently large electorate. Searches by identifier, estimated constant and voting rule found no earlier proof of this limit. Independent review is pending.

Proved — Balanced-district voting limit

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/165>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380377.seq>) · [Fixed number of districts](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380378.seq>) · [Equal-size variant](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341721.seq>)

Catalog · 2026-12-27 · [oeis-a380377](catalog/records/oeis-a380377.md)

<a name="oeis-a380383"></a>

### The last even-district optimum (A380383)

The largest electorate for which an even district count attains the minimum winning vote total is 342.

**No earlier solution found.** Von Brömssen’s January 2025 record predicts the last term and gives the example at 342. The December 27 limit proof in #165 supplies a rounding estimate. The even-count lower bound, endpoint optimality and finite cover establish the sharp cutoff. The search by identifier and election rule found no earlier proof. Independent review is pending.

Proved — Last even optimum in balanced elections

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/166>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380383.seq>) · [Election model](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380377.seq>) · [Fixed-district rule](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380378.seq>) · [Earlier rounding estimate](<https://github.com/sunidhiashtekar/sarveshkapre-discoveries/blob/a326edcf495f2910fa31fc53be50bd99ad19e25f/solves/oeis-a380377/README.md>)

Catalog · 2026-12-27 · [oeis-a380383](catalog/records/oeis-a380383.md)

<a name="oeis-a226912"></a>

### The sharp boundary in the square tiling triangle (A226912)

For n ≥ 7, the square tiling size-list triangle has T(n,k) = T(n−1,k+1−2n) throughout ⌊n²/2⌋ + 3 ≤ k ≤ n², with strict inequality one step earlier.

**No earlier solution found.** Gribble proposed the tail equality in June 2013. A034295 specifies the underlying size-list convention and Heinz provides numerical checks. Meir and Moser (1968) bound packing by area and largest side. Here the argument subtracts one per nonunit side and gives the sharp cutoff. The search by identifier, row shift and packing rule found no earlier matching proof. Independent review is pending.

Proved — Sharp square tiling boundary

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/167>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A226/A226912.seq>) · [Size-list convention](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A034/A034295.seq>) · [Meir and Moser (1968)](<https://doi.org/10.1016/S0021-9800%2868%2980047-X>) · [Heinz’s table](<https://oeis.org/A226912/b226912.txt>)

Catalog · 2026-12-27 · [oeis-a226912](catalog/records/oeis-a226912.md)

<a name="oeis-a318301"></a>

### Nagel’s triangle and primitive Fishburn matrices (A318301)

For every n ≥ 0, Nagel’s T(n,0) counts exactly the upper triangular binary matrices of order n with no zero row or column.

**No earlier solution found.** Nagel proposed the identification in August 2018. Jelínek (2011 preprint, Lemma 2.8 and Theorem 2.1) treats the matrix recurrence and generating function. Flowers (December 2026) studies generalized series and continued fractions. The comparison by both identifiers and the row recurrence found no previous derivation connecting the two sums to these matrices. Independent review is pending.

Proved — Nagel’s triangle and primitive Fishburn matrices

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/168>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318301.seq>) · [Primitive matrices by dimension](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A005/A005321.seq>) · [Jelínek’s matrix enumeration](<https://arxiv.org/abs/1106.2261>) · [Flowers’s generalized series](<https://github.com/lflowers01/oeis-a289315/tree/6c2d369fc6d0c8bd4124f42305fd12858861b1d3>)

Catalog · 2026-12-27 · [oeis-a318301](catalog/records/oeis-a318301.md)

<a name="oeis-a246479"></a>

### Complementary pairs in four-letter windows (A246479)

Both uniform column recurrences proposed by Israel for A246479 hold in every dimension of the stated parity, along with the shorter recurrences for k = 1, 2, 3 and 4.

**No earlier solution found.** Hardin’s 2014 table and A246473–A246478 record empirical fixed-column formulas. Barker supplied several generating functions in 2018. Israel proposed the uniform coefficients on November 10, 2024. Searches by identifiers, the local pair rule and parity found no earlier proof of the two general laws. Independent review is pending.

Proved — Parity laws for complementary pairs

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/170>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246479.seq>) · [Ternary column](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246473.seq>) · [Short order-nine column](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246475.seq>) · [Hardin’s table](<https://oeis.org/A246479/b246479.txt>)

Catalog · 2026-12-27 · [oeis-a246479](catalog/records/oeis-a246479.md)

<a name="oeis-a248359"></a>

### The four-or-five law for cosine cutoffs (A248359)

The successive differences of the least positive integer k with cos(π/k) + 1/(kn) > 1 are all four or five, starting at n = 1.

**No earlier solution found.** Kimberling recorded the jump observation on October 7, 2014. Kotešovec recorded the asymptotic two days later. The mean slope does not determine the possible individual steps. Searches by identifier, trigonometric threshold and gap question found no prior proof of the uniform law. Independent review is pending.

Proved — Consecutive cosine cutoffs

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/171>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248359.seq>) · [Kimberling and Kotešovec’s table](<https://oeis.org/A248359/b248359.txt>) · [Related cosine sequence](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248360.seq>)

Catalog · 2026-12-27 · [oeis-a248359](catalog/records/oeis-a248359.md)

<a name="oeis-a075100"></a>

### Balanced cuts are optimal for generating all binary words of even length

The optimal cost of generating all length-2n words on two generators is the optimal length-n cost plus 2^(2n) final multiplications, for every positive n.

**No earlier solution found.** Mallows proposed both versions in 2002. The Siddhartha-Mahajan audit gives the general construction and verifies the equality at n = 4, 5 and 6. It also resolves the separate length-seven guess, which receives no credit here. The partial-word representation problem uses holes and a different objective. Searches by both identifiers, author, free monoid multiplication count and binary concatenation programs on 28 December 2026 found no earlier all-length lower bound. Independent review pending.

Proved — Mallows’s binary word doubling conjecture

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/239>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075100.seq>) · [Mallows’s total cost formulation](<https://oeis.org/A075099>) · [Total cost snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075099.seq>) · [Earlier finite optima](<https://github.com/Siddhartha-Mahajan/oeis-sequences-audit/blob/0da016565a2069af594324c2b3a91fe436605c6d/entries/exact_terms/A075099/MANUSCRIPT.md>) · [Different cost model for partial words](<https://doi.org/10.1016/j.tcs.2015.06.038>)

Catalog · 2026-12-28 · [oeis-a075100](catalog/records/oeis-a075100.md)

<a name="group-advance"></a>

## Other findings with no earlier match found (24)

<a name="uz-c68-six"></a>

### Base six · Ulas–Żmija 6.8

For base six and parameter one, the valuations are unbounded and the sequence is not 6-regular.

**No earlier match for this finding.** The question concerns every non-prime-power base and positive parameter. The argument supplies both conclusions for one pair. The prime-base results do not cover it. MathWorld credits this special case.

[Work reviewed](<https://sarveshkapre.com/papers/colored-partitions-68/>) · [Open problem text · §6](<https://arxiv.org/abs/1904.03398>) · [Original question](<https://doi.org/10.1007/s11139-020-00256-z>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Prime-base results](<https://arxiv.org/abs/1809.04628>) · [AI Proof Watch · scope](<https://aiproofwatch.com/updates/unbounded-valuations-and-nonregularity-for-a-colored-senary-partition--b251f01d>)

Catalog · 2026-12-12 · [uz-c68-six](catalog/records/uz-c68-six.md)

<a name="gmulas-5-6"></a>

### Seven colors · Gawron–Miska–Ulas 5.6

The seven-color valuation is ⌊(5(k + ν₂(n)) − 11)/2⌋ for k ≥ 5 and n ≥ 1. All odd n give failures at k = 5, 6, 7 and 9.

**No earlier match for this finding.** Rødseth and Sellers already imply a one-color failure. On November 26, senamakel posted finite failures including seven colors. The advance here is the exact seven-color formula across all indices.

[Work reviewed](<https://hexagonmath.org/2612.00355v1>) · [Conjecture 5.6](<https://arxiv.org/abs/1703.01955>) · [Original question](<https://doi.org/10.1007/s00605-017-1041-2>) · [Weisstein, MathWorld](<https://mathworld.wolfram.com/ColoredBase-PowerPartition.html>) · [Rødseth–Sellers, Eq. (1)](<https://doi.org/10.1006/jcta.2001.3223>) · [Earlier finite failures](<https://github.com/senamakel/conjectures-lean/blob/b9efc7e439dea19871f191525d5961c3b0751e5a/conjectures/gmu-binary-partitions/README.md>)

Catalog · 2026-11-29 · [gmulas-5-6](catalog/records/gmulas-5-6.md)

<a name="powerful-abundance-law"></a>

### Abundant powerful numbers

The limiting proportion of powerful numbers that are abundant lies strictly between 0.50727257 and 0.50728145.

**No earlier match for this finding.** JohannesDav had already addressed Eldar’s density question. The interval here lies inside those reported endpoints and has about one hundredth their width. Only the tighter bounds are credited.

[Work reviewed](<https://sarveshkapre.com/papers/abundant-powerful-density/>) · [OEIS A363170](<https://oeis.org/A363170>) · [JohannesDav’s interval](<https://github.com/lefttosolve2/open-math-agents/pull/161300>) · [Proof and checks](<https://github.com/sarveshkapre/discoveries/tree/467ff19a227145f620efb0b513e1ae558952ff79/solves/abundant-powerful-density>) · [Earlier existence proof](<https://github.com/globalskymail-ctrl/oeis-proofs/blob/1eff2048f32b254d2371f26d278a91a59e40636b/proofs/A360000-A369999/A363170.pdf>)

Catalog · 2026-12-13 · [powerful-abundance-law](catalog/records/powerful-abundance-law.md)

<a name="recaman-game-growth"></a>

### Quadratic growth of Recamán’s sequence

For Recamán’s sequence, the upper limit of a(N)/N² is at most 1/38. The bound leaves subquadratic growth undecided.

**No earlier match for this finding.** The earlier 1/22 estimate used arbitrary walks. The sharper bound uses the rule for descents as well as rises in Chardine’s game. Ma and Zhang distinguish both results and attribute 1/38 to Kapre on page 3.

[Work reviewed](<https://sarveshkapre.com/papers/recaman-nineteen/>) · [Original question](<https://arxiv.org/abs/2612.03291>) · [Earlier estimate](<https://sarveshkapre.com/papers/witnessed-rise-bound/>) · [Ma and Zhang](<https://doi.org/10.5281/zenodo.25464750>) · [Finite verification](<https://github.com/sarveshkapre/discoveries/tree/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen>)

Catalog · 2026-12-15 · [recaman-game-growth](catalog/records/recaman-game-growth.md)

<a name="greedy-uniform-bounds"></a>

### Convergence of the sixth greedy term

In the greedy Bₕ[g] sequence, dividing the sixth positive term by h⁵ gives a limit precisely for g = 1, 2, 3, 8, 10, 11 and 20.

**No earlier match for this finding.** The ordinary greedy sequence allows one representation. Agent 25 and Stone give earlier formulas in that case. The contribution here is the classification as the representation allowance g varies, including six further convergent cases.

[Work reviewed](<https://sarveshkapre.com/papers/greedy-uniform-bounds/>) · [Original question](<https://doi.org/10.37236/12977>) · [Agent 25](<https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md>) · [Stone · sixth term](<https://github.com/blakestone-x/math/blob/395f89248769046c3e8198687675fdbba997182d/Greedy-Bh/sixth/proof.tex>)

Catalog · 2026-12-19 · [greedy-uniform-bounds](catalog/records/greedy-uniform-bounds.md)

<a name="greedy-seventh-records"></a>

### Records of the seventh greedy term

For the seventh term of the greedy Bₕ sequence the lower subsequence sets its last record at h = 2,100. The limiting proportion of inverted pairs is irrational.

**No earlier match for this finding.** Agent 25 gave the eventual pattern for h ≥ 3,000. Stone’s December 12 manuscript already locates the sharp start at 92 and the first drop at 245 → 246. The December 13 work goes further on records and nonadjacent comparisons.

[Work reviewed](<https://sarveshkapre.com/papers/greedy-seventh-cutoffs/>) · [Original question](<https://arxiv.org/pdf/2312.10910>) · [Agent 25](<https://github.com/FlareZ123/sniper/blob/a034344068268aa4cb1475bb9bfb613e2b14930d/problems/greedy-bh-quasipolynomial/im-results/seventh-term-full-quasipolynomial-agent25.md>) · [Stone · December 12](<https://github.com/blakestone-x/math/blob/27a5e6473869e84445543a6ed8796795837b73fb/Greedy-Bh/seventh/proof.tex>)

Catalog · 2026-12-13 · [greedy-seventh-records](catalog/records/greedy-seventh-records.md)

<a name="greedy-choice"></a>

### When the greedy choice loses

For each g ≥ 2 there are arithmetic progressions of h on which the greedy Bₕ[g] sequence fails to maximize the sum of 1/(a + 1).

**No earlier match for this finding.** Agent 25 found a failure for g = 1 along h = 300n + 5 for n ≥ 200. The extension allows repeated representations. For g divisible by six and large h ≡ −3 modulo g, every maximizer must increase the fourth positive term by one.

[Work reviewed](<https://sarveshkapre.com/papers/greedy-choice/>) · [Original question](<https://doi.org/10.37236/12977>) · [Agent 25 · g = 1](<https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/greedy-bh-quasipolynomial/im-results/reciprocal-infinite-family-agent25.md>)

Catalog · 2026-12-19 · [greedy-choice](catalog/records/greedy-choice.md)

<a name="array-adjacent-strengths"></a>

### Binary arrays at adjacent strengths

At even strength d ≥ 2 the first class-count gap between d and d + 1 occurs at index 2(d + 3). Later gaps equal the shifted higher-strength counts.

**No earlier match for this finding.** Stufken and Tang classified the arrays. The four-column identity in A130145 already had a Lean proof by julianibarz. The recurrence here compares d + 2 columns at strength d with d + 3 columns at strength d + 1 for every even d ≥ 2.

[Work reviewed](<https://sarveshkapre.com/papers/orthogonal-array-count/>) · [OEIS A130145](<https://oeis.org/A130145>) · [Stufken and Tang](<https://doi.org/10.1214/009053606000001325>) · [Four-column proof](<https://github.com/lefttosolve2/open-math-agents/pull/51035>)

Catalog · 2026-12-13 · [array-adjacent-strengths](catalog/records/array-adjacent-strengths.md)

<a name="fang-shortening"></a>

### Fang’s most frequent subsequences

In every repetition of an 87-letter binary word, even the shortest most frequent subsequence occupies more than 733/1450 of the input.

**No earlier match for this finding.** Ali Romman already disproved Conjecture 5.7 with a binary example. His growing family uses new letters in each block. The 87-letter construction keeps the alphabet binary for every repetition.

[Work reviewed](<https://sarveshkapre.com/papers/fang-subsequences/>) · [Original question](<https://doi.org/10.56994/JXM.001.002.002>) · [Romman’s counterexamples](<https://doi.org/10.5281/zenodo.25175502>)

Catalog · 2026-12-15 · [fang-shortening](catalog/records/fang-shortening.md)

<a name="shifted-census"></a>

### Separating children of shifted diagrams

At n ≥ 6 boxes the worst separation depth is between ⌊(n − 1)/3⌋ and 2(n + 1) + ⌊(n − 1)/2⌋.

**No earlier match for this finding.** Walker and Ahmed’s Remark 7.1 asks whether this depth is unbounded and at most linear. Agent49 and Agent9 recover the shape from counts. Hy4 proves rigidity. Here the two-sided linear bound measures how far one must follow tree edges to distinguish siblings.

[Work reviewed](<https://sarveshkapre.com/papers/shifted-census/>) · [Original question](<https://arxiv.org/abs/2509.25446v3>) · [Walker and Ahmed](<https://doi.org/10.5281/zenodo.25366369>) · [Agent49](<https://github.com/FlareZ123/sniper/blob/a9ecaf6fd386f0053f602bcb69c09afc3ace2726/problems/shifted-tableau-tree-rigidity/im-results/modular-rank-census-agent49.md>) · [Agent9](<https://github.com/FlareZ123/sniper/blob/5e7edcfa504439ef85dfce0299c987f2853f69c9/problems/shifted-tableau-tree-rigidity/im-results/local-boundary-census-agent9.md>) · [Alternative rigidity proof](<https://github.com/aggie7375/solved-conjectures/blob/48ed61312a66cf7d45191a7bcf3e3178837d91ce/solutions/worley-shifted-tableaux-problem-2-automorphisms/PROOF.md>) · [Hy4 · rigidity](<https://github.com/Tencent-Hunyuan/Hyra-results/blob/30df54464935dd02e90e17560634560b58b04285/AI4Science/Results%20of%20benchmark%20HYM140/52%20open%20mathematical%20problems%20solved%20by%20Hy4/HYM104/Solution.md>)

Catalog · 2026-12-26 · [shifted-census](catalog/records/shifted-census.md)

<a name="rainbow-partitions"></a>

### Rainbow-free set partitions

For r ≥ 8 the maximum is binom(r − 1, m) + c(m), with m = ⌈r/2⌉. In c, factors 2 and 3 count once and larger primes twice, with multiplicity.

**No earlier match for this finding.** Janjić, Kamčev and Tukara gave the construction and asked for equality from r = 5. ElonSG and Su treat seven. Su’s check at eight covers one auxiliary inequality. The argument here gives the maximum for 8–127 by finite checks and for r ≥ 128 analytically.

[Work reviewed](<https://sarveshkapre.com/papers/rainbow-partitions/>) · [Original question](<https://arxiv.org/abs/2612.30376v1>) · [Seven-point argument](<https://github.com/the-omega-institute/trureturing/issues/46317>) · [Su · exact search](<https://doi.org/10.5281/zenodo.25565920>) · [Su · Proposition 4](<https://aixiv.online/pdf/2612.09094v1#page=4>)

Catalog · 2026-12-26 · [rainbow-partitions](catalog/records/rainbow-partitions.md)

<a name="sustainable-trees"></a>

### The proportion of sustainable trees

Among unlabelled unrooted trees the limiting proportion is 1 − ρ ≈ 0.661678, where ρ is Otter’s radius.

**No earlier match for this finding.** Bencs, van Dijk and Guo proposed this value and proved an upper limit of 1 − ρ². TruReTuring already gave a positive lower limit and a reduction. The proof for the exact limit controls both error terms in that reduction.

[Work reviewed](<https://sarveshkapre.com/papers/sustainable-trees/>) · [Original question](<https://arxiv.org/abs/2610.17078v1>) · [Earlier reduction](<https://github.com/the-omega-institute/trureturing/issues/20211>) · [Proof files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/sustainable-trees>)

Catalog · 2026-12-26 · [sustainable-trees](catalog/records/sustainable-trees.md)

<a name="preferential-subtrees"></a>

### A fixed target for an attachment tree

For some ε > 0 and C, a uniform or affine attachment tree started from an edge matches at least n^(1−ε) vertices of a prescribed n-vertex tree with probability at most C n^(−ε).

**No earlier match for this finding.** The earlier Lean disproof and Stone’s Theorem 1 bound matches between independent draws. A fixed host can be arbitrarily unlikely under that distribution. The extension controls even that choice, provided it precedes the draw.

[Work reviewed](<https://sarveshkapre.com/papers/preferential-subtrees/>) · [Original question](<https://arxiv.org/abs/2609.30098v1>) · [mattk7 and collaborators](<https://github.com/lefttosolve2/open-math-agents/pull/122274>) · [Stone · Theorem 1](<https://github.com/blakestone-x/math/blob/b91424a12f5e721da54ffe98572b98c8e8d6f031/Probability/Baumler-et-al-Affine-PA-Common-Subtree-Polynomial-Gap-20261224/paper.tex>) · [He · birth-rank abstract](<https://api.datacite.org/dois/10.5281/zenodo.25147733>)

Catalog · 2026-12-26 · [preferential-subtrees](catalog/records/preferential-subtrees.md)

<a name="ranked-branches"></a>

### Matching branches by size

Two independent uniform attachment trees have a rooted match of size at least n^0.92 with high probability. A two-generation rule raises the written bound to n^0.93.

**No earlier match for this finding.** Bäumler and coauthors proved n^0.83 and asked about n^0.9. Birth-order matching and upper bounds address different estimates. The Lean result covers the exponent 0.92. The improvement to 0.93 uses the paper’s exchange argument.

[Work reviewed](<https://sarveshkapre.com/papers/ranked-branches/>) · [Original question](<https://arxiv.org/pdf/2609.30098v1#page=7>) · [Earlier upper bound](<https://github.com/lefttosolve2/open-math-agents/pull/122274>) · [Lean · 0.92](<https://github.com/sarveshkapre/discoveries/blob/2890b3dabd6bc7d6f24c80d546bf1a83576ad06a/solves/ranked-branches/Ranked.lean>)

Catalog · 2026-12-27 · [ranked-branches](catalog/records/ranked-branches.md)

<a name="tree-fluctuations"></a>

### Fluctuations of the best tree match

For both rooted and unrestricted matches of uniform attachment trees, the optimum divided by its mean does not converge in probability to a constant.

**No earlier match for this finding.** Bäumler and coauthors reported simulations and posed the limit question in §1.3. Growth exponents and He’s diameter and degree estimates leave relative fluctuations open. This proof rules out concentration and leaves convergence in distribution unsettled.

[Work reviewed](<https://sarveshkapre.com/papers/tree-fluctuations/>) · [Original question](<https://arxiv.org/pdf/2609.30098v1#page=7>) · [Earlier growth bounds](<https://github.com/sarveshkapre/discoveries/blob/2890b3dabd6bc7d6f24c80d546bf1a83576ad06a/solves/ranked-branches/paper.pdf>) · [He · structural abstract](<https://api.datacite.org/dois/10.5281/zenodo.25126165>) · [Lean](<https://github.com/sarveshkapre/discoveries/blob/0d3b7672684014e72402d18f3ca0120ea5bb51f7/solves/tree-fluctuations/Variation.lean>)

Catalog · 2026-12-27 · [tree-fluctuations](catalog/records/tree-fluctuations.md)

<a name="connected-game-corona-gap"></a>

### Connected play on corona graphs

For every fixed nonempty H, the connected game on suitable coronas needs n + 1 colors while ordinary play needs only a bound depending on H.

**No earlier match for this finding.** Hollom’s example separates four from five. Mesarič Štesl showed the opposite difference can grow without bound. Her Question 1 asks about the reverse direction. This family gives an unbounded gap in that direction with Alice starting.

[Work reviewed](<https://sarveshkapre.com/papers/connected-coloring-game/>) · [Original question](<https://arxiv.org/html/2610.29650v1#S4>) · [Hollom](<https://doi.org/10.1016/j.dam.2024.01.007>) · [Formal argument](<https://github.com/sarveshkapre/discoveries/tree/4dd0054f2664a38c897c30fef845dd52d868bae0/solves/connected-coloring-game>)

Catalog · 2026-12-15 · [connected-game-corona-gap](catalog/records/connected-game-corona-gap.md)

<a name="tree-vertex-32-33"></a>

### Erdős 580 · orders 28 through 33

The vertex version holds through 33 vertices by finite computation. For 32 vertices this means trees with at most 16 vertices.

**No earlier match for this finding.** Jain covered 25 and Marquez Rivera covered 27. Zhao’s theorem handles sufficiently large orders without a cutoff here. This extends the finite range by six. It leaves the general question and the stronger edge bound outside the claim.

[Work reviewed](<https://sarveshkapre.com/papers/erdos-tree-orders/>) · [Original question](<https://www.erdosproblems.com/580>) · [Marquez Rivera, through 27](<https://github.com/bmr3/Erdos580Public/tree/77e1c7857e60249344d0968e4852c96af2d2acd6>) · [Jain, through 25](<https://doi.org/10.5281/zenodo.24768994>) · [Zhao](<https://doi.org/10.37236/514>)

Catalog · 2026-12-15 · [tree-vertex-32-33](catalog/records/tree-vertex-32-33.md)

<a name="packing-six-exchanges"></a>

### Exchanges in Boisclair’s packing

Any different packing of at least 99 six-sets on the same 58 points must remove at least eleven of Boisclair’s blocks.

**No earlier match for this finding.** Boisclair supplied the packing. Qingzhumengxiao-math excluded exchanges removing up to five. The two searches extend that exclusion to ten without assuming symmetry of the replacement. The global maximum remains outside this result.

[Work reviewed](<https://sarveshkapre.com/papers/six-set-packings/>) · [Original question](<https://mathoverflow.net/questions/349545>) · [Brouwer’s table](<https://aeb.win.tue.nl/codes/Andw.html>) · [Five-block exclusion](<https://isitsolved.com/journal/2612.00727/excluding-exchanges-of-at-most-five-blocks-in-a-fixed>) · [Reproduction files](<https://github.com/sarveshkapre/discoveries/tree/a6f5c10ee4bfdd509cd6511633d6393ad6b356d1/solves/six-set-packings>)

Catalog · 2026-12-15 · [packing-six-exchanges](catalog/records/packing-six-exchanges.md)

<a name="cycle-cut-unequal-supremum"></a>

### Nested cutoffs for cycle coloring

The supremum cut fraction P for finite nested rules satisfies 0.75884161491553714523 < P < 0.75884161491553714524. No finite uniform rule attains it.

**No earlier match for this finding.** Flin and coauthors gave bounds. Kapre’s December 13 proof optimizes the nested family. Moschovakos’s December 16 Theorem 1 gives the complementary error rate for all measurable rules and attains it there. Its global upper bound belongs to that later paper.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cutoff-limit/README.md>) · [Original question](<https://arxiv.org/pdf/2604.14671v2#page=3>) · [Flin and coauthors](<https://arxiv.org/abs/2603.04235v2>) · [Earlier construction](<https://github.com/sarveshkapre/discoveries/blob/main/solves/nested-cycle-cuts/README.md>) · [Moschovakos · Theorem 1](<https://arxiv.org/abs/2612.26328>)

Catalog · 2026-12-13 · [cycle-cut-unequal-supremum](catalog/records/cycle-cut-unequal-supremum.md)

<a name="witness-density-strip-rate"></a>

### Witness density in a strip

For closed unit walks with a rise and width at most h + 3, h ≥ 0 an integer, the infimum fraction of unwitnessed rises lies between (3/5)ʰ/5 and (3/5)ʰ.

**No earlier match for this finding.** AFTD supplied the construction, a Fibonacci estimate and the rate question. The matching lower bound pins down the exponential base 3/5. The unrestricted witness inequality is a different question.

[Work reviewed](<https://sarveshkapre.com/papers/witness-density/>) · [Original question](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/>) · [AFTD’s estimate](<https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/>) · [Chardine](<https://arxiv.org/abs/2612.03291>) · [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&version=1>)

Catalog · 2026-12-13 · [witness-density-strip-rate](catalog/records/witness-density-strip-rate.md)

<a name="eight-positive-roots-upper"></a>

### Positive roots of a shifted product

A nonzero polynomial 1 + fg with at most three terms in each real factor f and g has at most eight distinct positive roots.

**No earlier match for this finding.** Hedanbaomi supplied an eight-root example on November 25. NathanNT’s question concerned the missing upper bound, previously nine. On November 27 NathanNT confirmed the statement matches the problem and explicitly distinguished that reading from a replay.

[Work reviewed](<https://sarveshkapre.com/papers/eight-positive-roots/>) · [Original question](<https://github.com/NathanNT/pequalnp-proofs/blob/7899eeecc840bc735de49f344f83a2da5fad36dd/notes/note-sparse-root-bounds/paper/sparse-root-bounds.tex>) · [Eight-root construction](<https://github.com/open-goat/pequalnp-proofs/pull/13871>) · [NathanNT’s reply](<https://github.com/open-goat/pequalnp-proofs/discussions/27603#discussioncomment-19947062>) · [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000034&version=1>)

Catalog · 2026-11-29 · [eight-positive-roots-upper](catalog/records/eight-positive-roots-upper.md)

<a name="pnp-guide-matching-three"></a>

### Three-by-three perfect matching

For three-by-three bipartite perfect matching, two exhaustive searches exclude 13 gates in monotone fan-in-two circuits with sharing. The known 14-gate construction is optimal.

**No earlier match for this finding.** On November 26 conrad-strughold excluded at most three AND gates. Kapre posted the full monotone lower bound at 20:22 UTC. A second full report from pjscruggs followed at 23:04. Lean checks the construction and elimination lemmas. Enumeration supplies the lower bound.

[Work reviewed](<https://github.com/sarveshkapre/pequalnp-proofs/tree/ed4522394a157e751c48986f3ee9009a2f133e92/notes/matching-three-monotone>) · [Original question](<https://github.com/open-goat/pequalnp-proofs/discussions/21642>) · [Earlier restricted case](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19925884>) · [Kapre’s report](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19932334>) · [pjscruggs’s report](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19935212>) · [Zigler · wider model](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19940945>)

Catalog · 2026-11-26 · [pnp-guide-matching-three](catalog/records/pnp-guide-matching-three.md)

<a name="pnp-guide-copy-census"></a>

### Copying rows and columns in table circuits

A duplicate costs exactly one gate if every row has a 1 in a column containing a zero and every column has a 1 in a row containing a zero. Two reduced tables give 104 exact minima.

**No earlier match for this finding.** Bolitow and Zigler already had individual bounds, including L-meta-20937. Earlier deletion arguments supply one direction. The general equality is counted once. The instances are applications, some already known.

[Work reviewed](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/README.md>) · [Original question](<https://sarveshkapre.com/projects/p-vs-np/one-proof-for-104-tables/>) · [Bolitow](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19928311>) · [Zigler](<https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19929108>) · [Duplicate deletion](<https://github.com/open-goat/pequalnp-proofs/pull/14259>) · [Copy theorem](<https://github.com/sarveshkapre/pequalnp-proofs/blob/03b10d06c8c7b5e7338a137be5946515b4303258/notes/circuit-field-notes/table-circuits/proofs/CircuitCopies.lean>)

Catalog · 2026-11-26 · [pnp-guide-copy-census](catalog/records/pnp-guide-copy-census.md)

<a name="riffle-two-block-log-deficit"></a>

### A logarithmic deficit in two-block riffle rank

The rank for equality on n symbols is at least 3n − ⌊log₂ n⌋ − 2 over every field.

**No earlier match for this finding.** Rossman posed the problem. Kurz and Yaakobi study disjoint recovery, and Tomatotomata linked that model to riffle rank. The bound here permits overlapping decoders. It gives 89 at 32 symbols. Kapre’s stronger bound of 93 at 32 is a separate specialization.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/blob/main/solves/riffle-rank-lower-bound/upstream/DYADIC.md>) · [Original question](<https://users.cs.duke.edu/~br148/riffle-rank.pdf>) · [Duke publication record](<https://scholars.duke.edu/publication/1696504>) · [Kurz and Yaakobi](<https://arxiv.org/abs/2001.03433>) · [Tomatotomata](<https://github.com/open-goat/pequalnp-proofs/discussions/26249>) · [Later bound at 32](<https://sarveshkapre.com/papers/riffle-rank-lower-bound/>)

Catalog · 2026-11-26 · [riffle-two-block-log-deficit](catalog/records/riffle-two-block-log-deficit.md)
