# Literature review

As of 2027-01-02. The review starts with the 48 results originally highlighted in Discoveries and includes subsequent comparisons supplied with individual proof packages. These comparisons record the searches reported by contributors. Independent review of the additional claims remains pending.

Of 168 cases, 141 had no earlier match in the sources checked. We found 20 earlier solutions and 2 direct consequences of earlier work. Priority remains unclear in 5 cases. The 141 include 92 conjectures proved and 23 disproved across 112 problems, plus 29 other findings.

**No earlier match found** is a search result. Historical priority remains unproven.

[Online review](https://sarveshkapre.com/discoveries/literature/) · [Searches and sources](data/priority-review.json) · [Catalog at the start of the review](https://github.com/sarveshkapre/discoveries/blob/56cb002aa1524042dfd073cb30937e3ded5a7d60/data/records.json)

- [Earlier solutions (20)](#group-earlier)
- [Direct consequences of earlier work (2)](#group-consequence)
- [Unresolved priority (5)](#group-unclear)
- [Conjecture resolutions with no earlier match found (112)](#group-answer)
- [Other findings with no earlier match found (29)](#group-advance)

## How the comparisons work

For each case, the search started from the original question, relevant names and statement, with separate Crossref and DataCite searches. Follow-up searches used arXiv, public proofs and repository histories, OEIS entries, preprints and citations where relevant.

The comparison uses publicly dated arguments, including AI-assisted work and formal proofs. A statement alone does not establish a solution. A matching abstract without an accessible proof leaves priority unresolved. Catalog dates identify entries and may differ from the first public proof. Commit dates and preprint dates help establish chronology, but may not identify the first public disclosure. Dates without a year refer to 2026.

An earlier special case narrows the claim. A new proof or Lean check can add value even when an earlier argument gives the same result. Joint work counts once. Failure to find a match cannot establish priority. This review does not certify correctness or peer review.

<a name="group-earlier"></a>

## Earlier solutions (20)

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

<a name="oeis-a277059"></a>

### Least multipliers for nonzero digits in long repunits (A277059)

All three minimum formulas of A277059 hold for every base n ≥ 2, with a common threshold for all nonzero digits in a fixed base.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Blake Stone’s archive already covers all three classes of bases for the least multiplier. Independent review remains pending.

Proved — The least multiplier for long repunits

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/174>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A277/A277059.seq>) · [Decimal case](<https://oeis.org/A277057>) · [Related all-digit proof](<https://github.com/lefttosolve2/open-math-agents/pull/53895>) · [Stone’s earlier solution](<https://github.com/blakestone-x/math/commit/4783d59212b69c9446c4926e1708620710116657>)

Catalog · 2026-12-27 · [oeis-a277059](catalog/records/oeis-a277059.md)

<a name="oeis-a361529"></a>

### Least periods for noncrossing partitions with distinct block sizes (A361529)

The noncrossing partition count with pairwise distinct block sizes has least periods 4 mod 2 and 18 mod 3 for all indices starting at zero.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection established the two minimal periods using the Kreweras enumeration. Independent review remains pending.

Proved — The two periods for noncrossing partitions

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/176>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361529.seq>) · [Kreweras 1972](<https://doi.org/10.1016/0012-365X(72)90041-6>) · [Fixed block sizes](<https://oeis.org/A306438>) · [Earlier period proof](<https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/63c4f4632be3ff3273ae143bce9baff20bb72628>)

Catalog · 2026-12-27 · [oeis-a361529](catalog/records/oeis-a361529.md)

<a name="oeis-a249227"></a>

### Two extensions for every valid ternary word (A249227)

There are 243 · 2ⁿ ternary words of length n+5 avoiding a pair with twice its sum equal to the sum of the other four entries of any six consecutive positions, for all n ≥ 1.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane had verified this formula with a separate Python transfer check. Perez Fontelles also treated this sequence. Independent review remains pending.

Proved — Hardin’s ternary window recurrence

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/163>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249227.seq>) · [Hardin’s table, column 2](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A249/A249233.seq>) · [Cassaigne et al., adjacent blocks](<https://arxiv.org/abs/1106.5204>) · [Quantavane certificate](<https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F9b/QVOEIS/A249227.lean>) · [Perez Fontelles on A249227](<https://github.com/astrafala/Conjectures/blob/main/papers/12501-13000/12738-PROOF.pdf>)

Catalog · 2026-12-27 · [oeis-a249227](catalog/records/oeis-a249227.md)

<a name="oeis-a246479"></a>

### Complementary pairs in four-letter windows (A246479)

Both uniform column recurrences proposed by Israel for A246479 hold in every dimension of the stated parity, along with the shorter recurrences for k = 1, 2, 3 and 4.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Shah and Ren recorded proofs of the two general parity recurrences before this submission. Independent review remains pending.

Proved — Parity laws for complementary pairs

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/170>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246479.seq>) · [Ternary column](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246473.seq>) · [Short order-nine column](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A246/A246475.seq>) · [Hardin’s table](<https://oeis.org/A246479/b246479.txt>) · [Shah on A246479](<https://github.com/het4rk/OEIS-A246479-proof>) · [Ren on A246479](<https://github.com/Asakitan/oeis-a246479/blob/proof-v1.0.1/PROOF.md>)

Catalog · 2026-12-27 · [oeis-a246479](catalog/records/oeis-a246479.md)

<a name="oeis-a248359"></a>

### The four-or-five law for cosine cutoffs (A248359)

The successive differences of the least positive integer k with cos(π/k) + 1/(kn) > 1 are all four or five, starting at n = 1.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Sharma’s December 22 result already proves that every successive difference is four or five. Independent review remains pending.

Proved — Consecutive cosine cutoffs

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/171>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248359.seq>) · [Kimberling and Kotešovec’s table](<https://oeis.org/A248359/b248359.txt>) · [Related cosine sequence](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A248/A248360.seq>) · [Sharma’s earlier proof](<https://github.com/AAdityaisme/open-math-problem/blob/9800e76b1113de4d74e84b69130f48e880121273/conjectures/cos-least-k/RESULT.md>)

Catalog · 2026-12-27 · [oeis-a248359](catalog/records/oeis-a248359.md)

<a name="oeis-a403329"></a>

### The minimum permanent of a Hessenberg–Toeplitz matrix (A403329)

The argument proves that the increasing assignment from subdiagonal to top-right corner attains the minimum for n ≥ 2. The values begin a(2) = 7 and a(3) = 24, then satisfy a(n) = 4a(n−1) − 2a(n−2) for every n ≥ 4.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Franco Celeste proved the minimum and recurrence before this submission. Shih also determined the equality cases. Independent review remains pending.

Proved — The minimum permanent of a Hessenberg–Toeplitz matrix (A403329)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/153>) · [OEIS question](<https://oeis.org/A403329>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A403/A403329.seq>) · [Sik’s search notes](<https://github.com/FatihSik/oeis/blob/44f33375de33f2bd1beb49803e713a3ee4617f4a/A403325-hessenberg-toeplitz/README.md>) · [Shih on equality](<https://doi.org/10.5281/zenodo.25430374>) · [Celeste on the minimum](<https://github.com/FrancoCelesteAI/a403329/blob/7e0cb99728bbc74902749f178ed0dacb44a74cd7/written/proof.md>)

Catalog · 2026-12-27 · [oeis-a403329](catalog/records/oeis-a403329.md)

<a name="oeis-a062747"></a>

### The unsigned ternary staircase recurrence (A062747)

The argument proves n(2n+1)a(n) = (4n−3)(13n−4)a(n−1) + 6(3n−1)(3n−2)a(n−2) with a(0) = 1 and a(1) = 7.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection already proves Bala’s recurrence from the explicit finite sum. Independent review remains pending.

Proved — The unsigned ternary staircase recurrence (A062747)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/154>) · [OEIS question](<https://oeis.org/A062747>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A062/A062747.seq>) · [Signed staircase definition](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A062/A062746.seq>) · [Earlier finite-sum proof](<https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/f94ee99a44561beacd762e6470401d49fc02e975>)

Catalog · 2026-12-27 · [oeis-a062747](catalog/records/oeis-a062747.md)

<a name="oeis-a184628"></a>

### Fourth-root fractional parts and the cube law (A184628)

The argument proves a(1) = 2, a(n) = n³ for n ≥ 2 and the full recurrence at n ≥ 6. It does not address the separate comparison with A066023.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Aaditya Sharma’s collection gives the cubic law, the exceptional index and the recurrence. Independent review remains pending.

Proved — Fourth-root fractional parts and the cube law (A184628)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/155>) · [OEIS question](<https://oeis.org/A184628>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A184/A184628.seq>) · [Robert Israel’s related estimate](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A184/A184634.seq>) · [Earlier cubic law](<https://github.com/AAdityaisme/open-math-problem/blob/9800e76b1113de4d74e84b69130f48e880121273/conjectures/fracroot-floor/RESULT.md>)

Catalog · 2026-12-27 · [oeis-a184628](catalog/records/oeis-a184628.md)

<a name="oeis-a230063"></a>

### Complementary diagonal neighbours in ternary strips (A230063)

The argument proves a(1) = 0, a(2) = 9, a(3) = 45 and a(n) = 7a(n−1) + 14a(n−2) − 8a(n−3) for n ≥ 4. Mathar’s A190981 identity follows for n ≥ 1.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane had already verified the formulas using a transfer model checked separately in Python. Perez Fontelles also treated this array. The present Lean proof starts with the array count. Independent review remains pending.

Proved — Complementary diagonal neighbours in ternary strips (A230063)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/156>) · [OEIS question](<https://oeis.org/A230063>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A230/A230063.seq>) · [Orlovsky’s companion sequence](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A190/A190981.seq>) · [Quantavane certificate](<https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F2Nlf/QVOEIS/A230063.lean>) · [Perez Fontelles on A230063](<https://github.com/astrafala/Conjectures/blob/main/papers/12001-12500/12343-PROOF.pdf>)

Catalog · 2026-12-27 · [oeis-a230063](catalog/records/oeis-a230063.md)

<a name="oeis-a318062"></a>

### Unequal neighbours on a binary strip (A318062)

The argument proves the sequence starts 1, 5, 18, 67 and satisfies a(n) = 3a(n−1) + 3a(n−2) − a(n−3) − a(n−4) for every n ≥ 5.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Quantavane gave the recurrence with a separate transfer calculation. Perez Fontelles also treated this array. The present Lean proof works from the grid definition. Independent review remains pending.

Proved — Unequal neighbours on a binary strip (A318062)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/158>) · [OEIS question](<https://oeis.org/A318062>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318062.seq>) · [Companion array](<https://oeis.org/A318068>) · [Quantavane certificate](<https://github.com/arhancanli/quantavane-oeis-lean/blob/5573cabb213be256f91bccd977ad554f3db77e60/entries/stage7/F2/QVOEIS/A318062.lean>) · [Perez Fontelles on A318062](<https://github.com/astrafala/Conjectures/blob/main/papers/12001-12500/12218-PROOF.pdf>)

Catalog · 2026-12-27 · [oeis-a318062](catalog/records/oeis-a318062.md)

<a name="oeis-a285880"></a>

### Dominating sets of triangular stacked prisms (A285880)

The argument proves the recurrence, including the extra index n = 7 with a(0) = 1. The resulting generating function (1−z²−3z⁴−z⁶)/(1−7z−3z²−5z³+z⁴+3z⁵+z⁶+z⁷) has no cancellation, so the recurrence has minimal order.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. Saito’s result for paths of cliques already yields the generating function and minimal order. The written argument here corrects two terms omitted from the original numerator. The Lean recurrence is unchanged. Independent review remains pending.

Proved — Dominating sets of triangular stacked prisms (A285880)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/160>) · [OEIS question](<https://oeis.org/A285880>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A285/A285880.seq>) · [Mertens on domination polynomials](<https://cs.uwaterloo.ca/journals/JIS/VOL27/Mertens2/mertens12.pdf>) · [Saito on paths of cliques](<https://github.com/retortpasta/oeis-a285880/blob/e3a0a3258139f0ebdc92e677744ee29f28db9992/README.md>) · [Numerator review](<https://github.com/sarveshkapre/discoveries/pull/160#discussion_r5068667661>)

Catalog · 2026-12-27 · [oeis-a285880](catalog/records/oeis-a285880.md)

<a name="oeis-a247321"></a>

### Four-level walks and their endpoint generating functions (A247321, A247352)

The argument proves the recurrence v(n+4) = 3v(n+2) + 2v(n+1) − v(n) for any start and endpoint set. The ten generating functions resolve conflicting terms in the related entries.

**Earlier solution.** A later comparison on December 28, 2026 supersedes the original search conclusion. The Prizmic collection gives the two bounded-walk recurrences. The proof here also treats general endpoint predicates. Independent review remains pending.

Proved — Four-level walks and their endpoint generating functions (A247321, A247352)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/162>) · [OEIS question](<https://oeis.org/A247321>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247321.seq>) · [Second starting height](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247352.seq>) · [Earlier bounded-walk proof](<https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/6e218429cb6df70dbd8c949a2c383fea6668846c>)

Catalog · 2026-12-27 · [oeis-a247321](catalog/records/oeis-a247321.md)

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

## Unresolved priority (5)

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

<a name="oeis-a217022"></a>

### Pressure-two movements on a ladder

For every n ≥ 1 the number of A217022 movements is A052545(n) squared, with the stated sixth-order recurrence and Barker’s exact generating function.

**Priority unresolved.** A231997 identifies its third column with a shift of A217022. Adrian Perez Fontelles reported a recurrence for this column in September 2026. With the recorded identification and initial terms, the recurrence implies the square formula. The direct movement bijection is verified here. Priority of the formula remains uncertain. Independent review remains pending.

Proved — Checkerboard squares in A217022

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/248>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A217/A217022.seq>) · [Hardin’s table](<https://oeis.org/A217022/b217022.txt>) · [INRIA’s cubic recurrence](<https://oeis.org/A052545>) · [All board sizes](<https://oeis.org/A217028>) · [Fischer’s conjectural program](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a217/A217022.java>) · [Head and tail summation](<https://github.com/sarveshkapre/discoveries/pull/243>) · [Coefficient extraction](<https://github.com/sarveshkapre/discoveries/pull/193>) · [OEIS cross-reference in A231997](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A231/A231997.seq>) · [Perez Fontelles on column three, section 3](<https://github.com/astrafala/Conjectures/blob/claude/code-setup-guidance-xit8fk/papers/04501-05000/04802-PROOF.pdf>)

Catalog · 2026-12-28 · [oeis-a217022](catalog/records/oeis-a217022.md)

<a name="oeis-a272728"></a>

### First occurrences in Neretin’s reversal sequence (A272728)

The argument proves that the first occurrence is at 2^k−k for every k ≥ 1. The next k−1 values decrease by one at every step to zero.

**Priority unresolved.** A later comparison on December 28, 2026 supersedes the original search conclusion. The first-appearance assertion for the multiplicities in A272729, together with the unit steps and zero valleys in A272728, gives the same first-height law. The independent argument from prefix reversal remains useful. Historical priority of the index formula is uncertain. Independent review remains pending.

Proved — First occurrences in Neretin’s reversal sequence (A272728)

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/159>) · [OEIS question](<https://oeis.org/A272728>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272728.seq>) · [Reversal sequence definition](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272727.seq>) · [Multiplicity entry](<https://oeis.org/A272729>)

Catalog · 2026-12-27 · [oeis-a272728](catalog/records/oeis-a272728.md)

<a name="group-answer"></a>

## Conjecture resolutions with no earlier match found (112)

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

<a name="oeis-a325413"></a>

### Maximum omega-sequence sums of integer partitions (A325413)

The maximum starts 0, 1, 3, 5, 8, 9, 10 at n = 0 through 6, then equals n + 5. Its complement among nonnegative integers is exactly {2, 4, 6, 7, 11}.

**No earlier solution found.** Wiseman proposed the missing set on April 24, 2019. A325414 records a distribution and A325415 counts distinct sums. The source lists the maximum 14 at n = 9. Searches by number, iterated multiplicities and omega-sequences found no general proof. Independent review is pending.

Proved — Five omissions from the maximum omega-sequence sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/175>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325413.seq>) · [Distribution of scores](<https://oeis.org/A325414>) · [Distinct scores](<https://oeis.org/A325415>)

Catalog · 2026-12-27 · [oeis-a325413](catalog/records/oeis-a325413.md)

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

<a name="oeis-a205193"></a>

### Clockwise rises on binary rectangles (A205193)

For fixed k, A205193 satisfies the conjectured recurrence for odd k at n ≥ max(3, 2k) and the even law at n ≥ 2k−1. The bound for k = 1 excludes an index outside the table.

**No earlier solution found.** Hardin’s January 2012 entry already identifies the Fibonacci column. The November 28, 2026 proof by artnoage uses checkerboard diagonals on squares and proves Barker’s A205186 formulas. A signed boundary identity here gives a recurrence as the height varies independently of the width. Searches of the table, column and square identifiers and the clockwise edge condition turned up no earlier solution of the general case. Independent review is pending. Adrian Perez Fontelles treated columns 3 through 6 in September 2026. The contribution here is the general law for arbitrary width.

Proved — Two parity laws for clockwise rises

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/164>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205193.seq>) · [A205187, two columns](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A205/A205187.seq>) · [Earlier square solution by artnoage](<https://github.com/lefttosolve2/open-math-agents/pull/43373>) · [Refactored square proof](<https://github.com/lefttosolve2/open-math-agents/pull/162592>) · [Earlier columns 3–6](<https://github.com/astrafala/Conjectures/blob/main/papers/04501-05000/04780-PROOF.pdf>)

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

<a name="oeis-a389141"></a>

### The least universal multiplier for decimal halving is 68 (A389141)

The global minimum is 1, 5 or 15. The least universal multiplier is 68, and all the proposed individual thresholds and the exception at 4000 hold.

**No earlier solution found.** Sada posed the problems in 2025. Von Brömssen gave the lower bounds. John Aziz’s Project C proved coprime existence in December 2026. Searches by A389140, A389141, halving, multipliers and cutoffs found no earlier proof of the sharper complete claims. Independent review is pending.

Proved — The sharp decimal-halving multiplier

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/208>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A389/A389141.seq>) · [Companion halving problem](<https://oeis.org/A389140>) · [Halving problem snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A389/A389140.seq>) · [Aziz’s coprime existence proof](<https://github.com/johnaziz23/project-c/commit/ce3c187b059cca2c60ef90fb570b00cc472c2b97>) · [Branicky’s table](<https://oeis.org/A389140/b389140.txt>) · [Von Brömssen’s table](<https://oeis.org/A389141/b389141.txt>)

Catalog · 2026-12-28 · [oeis-a389141](catalog/records/oeis-a389141.md)

<a name="oeis-a074093"></a>

### Cloitre’s mean for the largest-divisor subtraction map (A074093)

The summatory count is asymptotic to CN for a constant strictly between 1.6 and 1.7.

**No earlier solution found.** Cloitre predicted this in August 2002. A060681 already supplies the forward map and the A074093 table enumerates finite data. Searches by both identifiers, proper-divisor preimage terminology, Cloitre and the numerical constant found no earlier proof of the limit. Independent review pending.

Proved — Largest-divisor subtraction has mean 1.61251779…

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/209>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A074/A074093.seq>) · [Karttunen’s table](<https://oeis.org/A074093/b074093.txt>) · [Forward map](<https://oeis.org/A060681>) · [Least prime factor](<https://oeis.org/A020639>)

Catalog · 2026-12-28 · [oeis-a074093](catalog/records/oeis-a074093.md)

<a name="oeis-a373016"></a>

### The equality indices for Greathouse’s next-square bounds (A373016)

Both bounds are attained infinitely often and their equality indices interlace, with upper equality precisely at square starting values.

**No earlier solution found.** Greathouse proposed sharpness in 2024. Israel identified the lower hits. A098301 supplies the older Pell sequence underlying the upper hits. Grigin treats fixed points. Searches by identifier, authors, sharp bounds and the Pell indices found no earlier proof of the upper equality classification. Independent review pending.

Proved — All sharp indices for A373016

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/210>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A373/A373016.seq>) · [Israel’s table](<https://oeis.org/A373016/b373016.txt>) · [Known lower equality indices](<https://oeis.org/A122770>) · [Half the upper indices](<https://oeis.org/A098301>) · [Grigin’s separate fixed-point proof](<https://github.com/IvanGrigin/oeis-lean-proofs/commit/2fae30056612efe988f96ccc120c0bdf10c0b22f>)

Catalog · 2026-12-28 · [oeis-a373016](catalog/records/oeis-a373016.md)

<a name="oeis-a337621"></a>

### A sharp doubling law for blank runs in the even Conant lattice (A337621)

On every antidiagonal the longest run of blank points changes by at most one from double its length when the index doubles.

**No earlier solution found.** Sigrist recorded the observation in 2020. McIlroy’s 2023 report supplies the weaving equations. JamesSlash already uses an 81-state automaton in the region count for A328078. Searches for Conant runs, A337621 and the midpoint property found no earlier proof of this bound. Independent review pending.

Proved — Doubling blank runs in A337621

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/212>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A337/A337621.seq>) · [Sigrist’s table](<https://oeis.org/A337621/b337621.txt>) · [McIlroy’s weaving equations](<https://digitalcommons.dartmouth.edu/cs_tr/385/>) · [The earlier region-count proof](<https://github.com/lefttosolve2/open-math-agents/pull/263887>)

Catalog · 2026-12-28 · [oeis-a337621](catalog/records/oeis-a337621.md)

<a name="oeis-a080606"></a>

### Exact failures of the spaced Golomb rounding laws (A080606 and A080607)

Cloitre’s rounding rules fail first at 665 for A080606 and 10 for the printed A080607 rule, or 155 for its symmetric extension. The analogous bound fails at every spacing d ≥ 2.

**No earlier solution found.** The 2003 entries and Neretin’s tables supply the sequences. Kevin Ryde explored prediction errors. Searches by both identifiers, indices, rounding, and generalized Golomb sequence found no earlier determination of these first failures. Independent review pending.

Disproved — Exact rounding failures in spaced Golomb sequences

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/213>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080606.seq>) · [Multiples of three](<https://oeis.org/A080607>) · [Second source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A080/A080607.seq>) · [Earlier error experiments](<https://github.com/gitpan/Math-NumSeq/blob/0a00932745ad521facac675f792e587fd248dedf/devel/golomb-sequence.pl>)

Catalog · 2026-12-28 · [oeis-a080606](catalog/records/oeis-a080606.md)

<a name="oeis-a093848"></a>

### The square-root deficit in Cloitre’s parity runs (A093848)

For Cloitre’s earliest increasing parity-run sequence, the deficit from twice the index is asymptotic to its square root with coefficient one.

**No earlier solution found.** Cloitre asked for the exponent in 2004. Mathar corrected the values in 2010. The ordinary Golomb law uses equal values within a run. Searches by identifier, run and endpoint prefixes, parity and self-description found no earlier answer to this exponent question. Independent review pending.

Proved — The exponent in A093848

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/214>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A093/A093848.seq>) · [Noe’s table](<https://oeis.org/A093848/b093848.txt>) · [Ordinary Golomb sequence](<https://oeis.org/A001462>)

Catalog · 2026-12-28 · [oeis-a093848](catalog/records/oeis-a093848.md)

<a name="oeis-a281579"></a>

### Arbitrarily long runs of twos in Sigrist’s sequence (A281579)

Sigrist’s fourth conjecture holds, with maximal blocks of twos of arbitrarily large length and starting index.

**No earlier solution found.** Sigrist posed both questions in 2017. McCarty identified the equivalent A380317 in 2025. The 2026 proof by bufoproover in deetilya’s accepted version supplies the unboundedness theorem and a related three-step argument. Searches for recurrence of twos, A281579, A281900 and A380317 identified no earlier solution of conjecture 4. Independent review pending.

Proved — Unbounded lengths of runs of twos in A281579

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/215>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A281/A281579.seq>) · [McCarty’s shifted sequence](<https://oeis.org/A380317>) · [Earlier unboundedness proof](<https://github.com/lefttosolve2/open-math-agents/pull/250808>) · [Original contributor](<https://github.com/lefttosolve2/open-math-agents/pull/201393>) · [Earlier submission](<https://github.com/lefttosolve2/open-math-agents/pull/171243>) · [Review of conjecture 5](<https://github.com/lefttosolve2/open-math-agents/issues/321581>)

Catalog · 2026-12-28 · [oeis-a281579](catalog/records/oeis-a281579.md)

<a name="oeis-a141204"></a>

### Cubic slopes for two coupled complementary pairs (A141204–A141207)

The six limits in A141204–A141207 hold with logarithmic errors in the four linear approximations.

**No earlier solution found.** Paul D. Hanna gave the constants, equations and tables in 2008. The four names and tables agree on the partition for Y despite the self-reference in one comment. Searches for A141204 through A141207, the cubic roots and asymptotic growth of greedy complementary systems identified no prior proof of the coupled assertion. Independent review pending.

Proved — Hanna’s coupled partitions

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/216>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A141/A141204.seq>) · [First complement](<https://oeis.org/A141205>) · [Second sequence](<https://oeis.org/A141206>) · [Second complement](<https://oeis.org/A141207>)

Catalog · 2026-12-28 · [oeis-a141204](catalog/records/oeis-a141204.md)

<a name="oeis-a132077"></a>

### Equal numbers of distinct digits and divisors (A132077)

A132077 has nth term asymptotic to n log n / P(4). The uniform comparison covers every integer cutoff.

**No earlier solution found.** Zumkeller defined A132077 in 2007. Greathouse proposed this asymptotic on 23 February 2017 and gave the related formula for A178739 on that day. A030628 supplies the ten-divisor shapes. Searches for both identifiers, distinct decimal digits and divisor counts, P(4) and the prime signature found no earlier proof of the digit condition. The proof uses the classical PNT. Independent review pending.

Proved — The decimal digit and divisor test

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/217>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A132/A132077.seq>) · [Prime products alone](<https://oeis.org/A178739>) · [Divisor classification](<https://oeis.org/A030628>) · [Prime zeta constant](<https://oeis.org/A085964>) · [Prime number theorem](<https://dlmf.nist.gov/27.12>)

Catalog · 2026-12-28 · [oeis-a132077](catalog/records/oeis-a132077.md)

<a name="oeis-a094186"></a>

### No limiting density in Cloitre’s prefix word (A094186)

The average of A094186 does not exist, with liminf at most 0.353 and limsup at least 0.359.

**No earlier solution found.** Cloitre’s 2004 sequence suggests convergence. Ratushnyak recorded eleven counts in 2012. Yamanouchi’s 2016 result on A267381 concerns long gaps, which alone allow convergence. Searches for A094186, A267379–81, the initial word, copying rule and letter densities identified no earlier disproof. Independent review pending.

Disproved — No density in the growing prefix word

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/218>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A094/A094186.seq>) · [Positions of ones](<https://oeis.org/A267379>) · [Zero runs](<https://oeis.org/A267381>) · [Letter table](<https://oeis.org/A094186/b094186.txt>)

Catalog · 2026-12-28 · [oeis-a094186](catalog/records/oeis-a094186.md)

<a name="oeis-a347750"></a>

### The three extra intersections in a row of rectangles (A347750)

A347750(n) equals 2 A159065(n+1) + 3 for every positive n.

**No earlier solution found.** Zabolotskii’s July 2025 observation and the July 24 question suggest the identity and projective geometry. Legendre (2009) and Blomberg, Shannon and Sloane (2020) treat interior crossings. A018808 counts grid lines including the direction excluded by the affine dual. Searches for A347750, A159065, A344993, A347751, dual grid lines and exterior intersections found no prior proof of the equality. Independent review pending.

Proved — The interior and exterior crossing identity

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/220>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A347/A347750.seq>) · [Regular crossings](<https://oeis.org/A159065>) · [Projective suggestion](<https://math.stackexchange.com/questions/5085248>) · [Grid lines](<https://oeis.org/A018808>) · [Earlier interior counts](<https://arxiv.org/abs/2009.07918>)

Catalog · 2026-12-28 · [oeis-a347750](catalog/records/oeis-a347750.md)

<a name="oeis-a061556"></a>

### Strict doubling for factorial abundancy thresholds (A061556)

Cloitre’s a(n+1) < 2a(n) holds for all n ≥ 2 in A061556.

**No earlier solution found.** Cloitre asked this in 2002. A360895 records a limiting ratio in 2023. The limit alone leaves all small cases unbounded. The 1962 Rosser–Schoenfeld estimates concern a prime product and the 2023 factorial paper gives asymptotics. Searches for A061556, A091440, A360895, strict doubling, factorial abundancy and explicit Mertens bounds found no prior proof over the full range. Independent review pending.

Proved — Strict doubling at every factorial threshold

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/221>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061556.seq>) · [Rosser and Schoenfeld, Theorem 8](<https://doi.org/10.1215/ijm/1255631807>) · [Earlier limit statement](<https://oeis.org/A360895>) · [Factorial asymptotics](<https://arxiv.org/abs/2308.09761>)

Catalog · 2026-12-28 · [oeis-a061556](catalog/records/oeis-a061556.md)

<a name="oeis-a368124"></a>

### Periods of the first symmetrized strip matching (A368124)

Every finite period of a nonzero point of A368121 is a multiple of four, proving the A368124 observation.

**No earlier solution found.** Nagel’s strip, Rosenthal and Pfoertner’s November 2023 reassignment and Pfoertner’s January 2024 first symmetrization define the map. A368125 supplies observed orbits. Searches for A368121, A368124, A368126, A368129, lattice cycle lengths and the named authors in English and German found no earlier proof. The second convention fails one local rule. Independent review pending.

Proved — Four divides every nontrivial strip period

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/222>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A368/A368124.seq>) · [First symmetrization](<https://oeis.org/A368121>) · [Strip bijection](<https://oeis.org/A307110>) · [Stable cell minimization](<https://oeis.org/A367150>) · [Pfoertner’s sample points](<https://www.randomwalk.de/sequences/a368125_start.txt>)

Catalog · 2026-12-28 · [oeis-a368124](catalog/records/oeis-a368124.md)

<a name="oeis-a081420"></a>

### The forced Fibonacci coefficient and Cloitre’s limit (A081420)

The unique eventual floor coefficient of A081420 tends to (9+√5)/2 and equals φ+4−nφ³/(φⁿ−1) for n ≥ 3.

**No earlier solution found.** Cloitre’s 2003 entry supplies the limit conjecture and n=3 example. The example uses the smaller root. Printed constant signs need correction at 2, 15 and 16. Searches by A081420, A001350, Cloitre, the numerical triples and the modular forcing recurrence found no earlier proof. Independent review pending.

Proved — Forced Fibonacci limit and floor remainder

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/223>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A081/A081420.seq>) · [Related leading coefficient](<https://oeis.org/A001350>) · [Ordinary Fibonacci sequence](<https://oeis.org/A000045>)

Catalog · 2026-12-28 · [oeis-a081420](catalog/records/oeis-a081420.md)

<a name="oeis-a342285"></a>

### The missing powers of two in Goldberg coordination layers (A342285)

For radius n > 1 in the A342285 sector graph, the layer size is six times A138591(n−1).

**No earlier solution found.** Sigrist gave the table, graph and conjecture on Sloane’s entry in 2021. Morse’s jOEIS class also enumerates this graph. Searches by A342285, A138591, GoldbergSectorLattice, tile and coordination sequence located no previous proof of the formula. Independent review pending.

Proved — Central layers of the Goldberg graph

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/224>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A342/A342285.seq>) · [Sigrist’s graph](<https://oeis.org/A342285/a342285.gp.txt>) · [Staircase numbers](<https://oeis.org/A138591>) · [Morse’s sector implementation](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/math/lattice/GoldbergSectorLattice.java>)

Catalog · 2026-12-28 · [oeis-a342285](catalog/records/oeis-a342285.md)

<a name="oeis-a252863"></a>

### Eulerian paths through a width-five strip (A252863)

For n ≥ 1 the Eulerian path count on the A252863 lattice graph satisfies a(n+2)=20a(n+1)−16a(n), beginning 1 and 16.

**No earlier solution found.** Audibert’s Table 36.2 gives seven values, Kholilurrohman gives 300, Israel supplied the conjectured recurrence in 2014 and Sequencelib records a synthesized rule. Searches by A252863, A004253, P(2n,5), Congo graphs, authors and initial terms located no earlier graph proof. Independent review pending.

Proved — Eulerian path recurrence for the width-five strip

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/225>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A252/A252863.seq>) · [Kholilurrohman’s counts](<https://oeis.org/A252863/b252863.txt>) · [Prior enumeration method](<https://www-alg.ist.hokudai.ac.jp/~thomas/TCSTR/tcstr_14_77/tcstr_14_77.pdf>) · [Companion sequence](<https://oeis.org/A004253>)

Catalog · 2026-12-28 · [oeis-a252863](catalog/records/oeis-a252863.md)

<a name="oeis-a213954"></a>

### Complete induced paths by endpoint on a three-wide strip

Three first-column lags in A213954 fail. Replacing them by same-column lags gives valid recurrences. All displayed A214121 endpoint laws hold.

**No earlier solution found.** Gribble published both questions in 2012. The literal failures can be seen in the original tables. The all-length corrections and end formulas require a proof. Searches for both IDs, Gribble, CNSAP, the endpoint sequences and induced paths located enumeration code and maximum-length results but no earlier proof of these laws. Independent review pending.

Proved — Gribble’s path recurrences in width three

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/226>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213954.seq>) · [Endpoint array](<https://oeis.org/A214121>) · [Endpoint source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A214/A214121.seq>) · [Gribble’s original program](<https://oeis.org/wiki/Complete_non-self-adjacent_paths%3AProgram>)

Catalog · 2026-12-28 · [oeis-a213954](catalog/records/oeis-a213954.md)

<a name="oeis-a213478"></a>

### The Fibonacci endpoint distribution of complete ladder paths

A213478 holds with first case k=1, A214119 holds in full, and the joint choice of starting column and terminal boundary has a Fibonacci count.

**No earlier solution found.** Gribble proposed both laws in 2012. A213106 treats total counts and the separate width-three transfer in #226 does not settle this ladder distribution. Searches by both identifiers, Gribble, terminal condition, induced ladder paths and Fibonacci numbers found no earlier proof of the endpoint laws. Independent review pending.

Proved — Fibonacci distribution for complete ladder paths

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/227>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213478.seq>) · [Endpoint counts](<https://oeis.org/A214119>) · [Endpoint source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A214/A214119.seq>) · [Gribble’s enumeration](<https://oeis.org/wiki/Complete_non-self-adjacent_paths%3AProgram>)

Catalog · 2026-12-28 · [oeis-a213478](catalog/records/oeis-a213478.md)

<a name="oeis-a082396"></a>

### Divisible prefix deficits in Cloitre’s word

The positive integral-quotient indices satisfy a(k)/k²→0, with at least 2^(7b) below 2^(13b) for b≥4000.

**No earlier solution found.** Cloitre’s 2003 question proposed 1/2, Xausa suggested zero in January 2025 and Adams-Watters gave the individual-letter rule in 2006. Searches by A082396, A082851, A082850, Cloitre, Xausa, divisibility of prefix deficits and quadratic growth found no earlier proof of this prediction. Independent review pending.

Proved — Asymptotic growth of A082396

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/228>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A082/A082396.seq>) · [Partial sums and discrepancy](<https://oeis.org/A082851>) · [Recursive word](<https://oeis.org/A082850>) · [Xausa’s table](<https://oeis.org/A082396/b082396.txt>)

Catalog · 2026-12-28 · [oeis-a082396](catalog/records/oeis-a082396.md)

<a name="oeis-a341943"></a>

### Fixed words of the run-end permutation

A341943 satisfies both proposed recurrences when indexed on the positive fixed points, with zero separate.

**No earlier solution found.** Sigrist proposed the recurrences in February 2021. The Gray-code relation in A341915 describes the transform. Fischer’s jOEIS code filters it. Searches for A341943, A341915, the initial terms, Sigrist and reversed Gray-code fixed points found no earlier proof of the classification. Independent review pending.

Proved — Fixed-point recurrences for reflected run ends

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/229>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341943.seq>) · [Run-end permutation](<https://oeis.org/A341915>) · [Definition snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341915.seq>) · [Fischer’s fixed-point filter](<https://github.com/archmageirvine/joeis/blob/063b80999f1625ee30ba3e14c64d322bd8c4c951/src/irvine/oeis/a341/A341943.java>)

Catalog · 2026-12-28 · [oeis-a341943](catalog/records/oeis-a341943.md)

<a name="oeis-a293836"></a>

### Nonnegative sums for the greedy integer mean

A293836 is nonnegative at every index. Its positive-index zeros are 6, 7 and the forward orbit of 16 under t ↦ 3t+1.

**No earlier solution found.** Navarrete proposed nonnegativity in October 2017. Corneth identified the candidate order that November. The unrelated generating function A052909 supplies the same tail of return indices. Searches by A293835–7, initial signs, least magnitude, integer mean and return indices found no earlier proof of the block law. Independent review pending.

Proved — Nonnegativity of greedy integer-mean sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/230>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A293/A293836.seq>) · [Greedy rule](<https://oeis.org/A293835>) · [Integer means](<https://oeis.org/A293837>) · [Related recurrence](<https://oeis.org/A052909>)

Catalog · 2026-12-28 · [oeis-a293836](catalog/records/oeis-a293836.md)

<a name="oeis-a082846"></a>

### A quintic limit for cyclic filling

The A082846 mean equals the specified quintic root near 2.0943093717, using the seed and anchor convention of the worked example.

**No earlier solution found.** Cloitre’s April 2003 entries predict a limit above two and suggest 2.07…. A082844 uses two letters, and Shallit’s January 2025 preprint treats A157196. Searches by A082846, A082847, the initial letters, both decimals, self-generating word means and Cloitre found no earlier proof of this limit. Independent review pending.

Proved — Limiting mean for Cloitre’s three-letter rule

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/231>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A082/A082846.seq>) · [Partial sums](<https://oeis.org/A082847>) · [Related two-letter sequence](<https://oeis.org/A082844>) · [Shallit on A157196](<https://arxiv.org/abs/2501.00784>)

Catalog · 2026-12-28 · [oeis-a082846](catalog/records/oeis-a082846.md)

<a name="oeis-a325909"></a>

### The least sequence with divisible alternating sums

The three formulas of A325909 give the unique earliest sequence under the literal signed divisibility constraints.

**No earlier solution found.** Sigrist proposed the triple formulas and a search in September 2019. LODA, Sequencelib and the ATP benchmark contain generators or program comparisons. Identifier, initial-term and alternating-divisibility searches found no earlier proof of lexicographic minimality against all admissible sequences. Independent review pending.

Proved — Lexicographic minimality of the proposed triples

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/232>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A325/A325909.seq>) · [Benchmark programs](<https://github.com/ai4reason/oeis-atp-benchmark/blob/4a80a91728dffea1407ee2f0b8f55622761935cc/pb/A325909.smt2>) · [LODA generator](<https://github.com/loda-lang/loda-programs/blob/25f6ffdc8b90488f0ead10feeeff2d1788e219ef/oeis/325/A325909.asm>) · [Related unsigned problem](<https://oeis.org/A019444>)

Catalog · 2026-12-28 · [oeis-a325909](catalog/records/oeis-a325909.md)

<a name="oeis-a061383"></a>

### How sparse are integer digit means?

The n log n upper bound in A061383 fails. For every fixed p≥0 integral, n(log n)^p/a(n) tends to zero.

**No earlier solution found.** Murthy introduced the sequence in 2001 and Greathouse asked the question in 2013. Flajolet and Sedgewick give a general large-powers estimate. Searches by A061383, digit averages, Greathouse, counting, tail estimates and logarithmic growth found generators and general methods but no prior solution for this sequence. Independent review pending.

Disproved — A061383 exceeds the n log n scale

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/233>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061383.seq>) · [Zumkeller’s table](<https://oeis.org/A061383/b061383.txt>) · [General coefficient method](<https://algo.inria.fr/flajolet/Publications/book.pdf#page=603>)

Catalog · 2026-12-28 · [oeis-a061383](catalog/records/oeis-a061383.md)

<a name="oeis-a144092"></a>

### Which entries of Barry’s Hankel triangle are odd?

For every row n the sum of the residues mod 2 in A144092 is A061338(n+1). A144093 asks the identical question.

**No earlier solution found.** Barry posed both versions in 2008. The comparison recurrence is in A061338 with a 2026 correction. Cigler treated power-of-two Hankel sequences in 2018 and backward Catalan shifts in 2023. Searches for A144092, A144093, A061338, shifted Hankel parity and Rueppel determinants located related shifts but no earlier row-sum solution. Independent review pending.

Proved — Barry’s parity triangle and the list merging recurrence

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/234>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A144/A144092.seq>) · [Parity triangle](<https://oeis.org/A144093>) · [A061338 recurrence](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A061/A061338.seq>) · [Cigler on related determinants](<https://arxiv.org/abs/1803.05164>) · [Backward shifts](<https://arxiv.org/abs/2306.07733>)

Catalog · 2026-12-28 · [oeis-a144092](catalog/records/oeis-a144092.md)

<a name="oeis-a399927"></a>

### The frequency of 1 in Untch’s isolation sequence oscillates

The frequency of 1 in A399927 has liminf at most 0.6013 and limsup at least 0.6018.

**No earlier solution found.** Untch gave the sequence and recursion in 2026. Irvine supplies a generator. Our A094186 argument also used triangular propagation but for a different word and different recursion. Searches by A399927, nearest larger term, topographic isolation, Untch and density found no earlier resolution of this frequency question. Independent review pending.

Disproved — No limiting frequency in A399927

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/237>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A399/A399927.seq>) · [Untch’s table](<https://oeis.org/A399927/b399927.txt>) · [Irvine’s implementation](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a399/A399927.java>) · [Earlier signed error method](<https://github.com/sarveshkapre/discoveries/pull/218>)

Catalog · 2026-12-28 · [oeis-a399927](catalog/records/oeis-a399927.md)

<a name="oeis-a339390"></a>

### Strictly increasing ratios for the five-step diagonal walk

A339390 is strictly log-convex, with consecutive ratios increasing to the indicated root of (x²−x−1)³ = 27x⁵.

**No earlier solution found.** Wang recorded the trend in 2020. Heinz gave a recurrence and Irvine implements it. Known diagonal asymptotics suggest the limit but do not settle the signs of all consecutive differences. Searches by A339390, five-step model, terms, asymptotic ratio and log-convexity on 28 December 2026 found no earlier proof of the uniform statement. Independent review pending.

Proved — Monotone ratios of the five-step walks

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/238>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A339/A339390.seq>) · [Wang and Yang’s project](<https://github.com/williamjwang/3D-Lattice-Paths>) · [Heinz’s table](<https://oeis.org/A339390/b339390.txt>) · [Irvine’s implementation](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a339/A339390.java>)

Catalog · 2026-12-28 · [oeis-a339390](catalog/records/oeis-a339390.md)

<a name="oeis-a075100"></a>

### Balanced cuts are optimal for generating all binary words of even length

The minimum intermediate count satisfies C(2n) = C(n) + 2ⁿ for n ≥ 2. Including outputs gives T(2n) = T(n) + 2^(2n) for n ≥ 1. For n ≥ 2 the intermediate pool of every optimum consists of all words of length n together with an optimal pool for length n. Every final cut is balanced.

**No earlier solution found.** Mallows proposed the two doubling formulas in 2002. The audit by Siddhartha Mahajan reports finite optima, including half-lengths 4, 5 and 6, and the general construction. The extension here proves that every optimal program must make balanced final cuts. Searches on December 28, 2026 by both OEIS identifiers, author, free monoid multiplication counts and binary concatenation programs found no earlier all-length proof or classification of minimizers. The cost formula and rigidity are counted together. Independent review remains pending.

Proved — Mallows’s binary word doubling conjecture

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/239>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075100.seq>) · [Mallows’s total cost formulation](<https://oeis.org/A075099>) · [Total cost snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A075/A075099.seq>) · [Earlier finite optima](<https://github.com/Siddhartha-Mahajan/oeis-sequences-audit/blob/0da016565a2069af594324c2b3a91fe436605c6d/entries/exact_terms/A075099/MANUSCRIPT.md>) · [Different cost model for partial words](<https://doi.org/10.1016/j.tcs.2015.06.038>) · [Rigidity supplement](<https://github.com/sarveshkapre/discoveries/tree/86af35db09e1f797780c0eb89b63f05afddf703a/solves/oeis-a075100-rigidity>)

Catalog · 2026-12-28 · [oeis-a075100](catalog/records/oeis-a075100.md)

<a name="oeis-a207169"></a>

### A pair of word counts for Hardin’s A207169 rectangles

For every height h ≥ 1 and width k ≥ 12, A207169 satisfies the order-nine width recurrence. The two shorter row recurrences and all seven empirical column formulas also hold.

**No earlier solution found.** Hardin proposed the recurrence in 2012. Adrian Perez Fontelles and Gaspard Moulinier proved the formulas for widths 1 through 5 in September 2026. The result here is the recurrence in width for every positive height. Stone treats A207167 at width six and iis 2611.00300 covers A207168 at width seven. Our A207453 argument shares the vertical rule only. Searches for A207169, the forbidden pairs and recurrence on 28 December 2026 found no all-height proof. Independent review pending.

Proved — All-height recurrence for the center-zero grids

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/240>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A207/A207169.seq>) · [Hardin’s table](<https://oeis.org/A207169/b207169.txt>) · [Stone’s width-six case](<https://github.com/blakestone-x/math/blob/545acdfe17dffc76d685d710a7164acc29761efc/MonotoneGrids/README.md>) · [Width-seven transfer study](<https://github.com/isitsolved/journal/blob/1afb51aa73977495b14c83436f3f46fd3a56c3e3/papers/iis-2611-00300-width-7-arrays-round-11-68-recurrences-2-closed-forms-and-21/README.md>) · [Earlier column encoding](<https://github.com/sarveshkapre/discoveries/pull/207>) · [Perez Fontelles and Moulinier on widths 1–5](<https://github.com/twentyseventhllc-lgtm/OEIS-Settled/blob/003d9c72abaf04c046fc7a4fb22c37a2aae22cb9/paper-sources/A207/A207169.tex>)

Catalog · 2026-12-28 · [oeis-a207169](catalog/records/oeis-a207169.md)

<a name="oeis-a250443"></a>

### Minimal recurrence for arrays with nondecreasing adjacent sums

For adjacent-sum arrays on 0 through q at width w with d = qw ≥ 2 the shortest recurrence on every tail has order 4d, with exact polynomial and alternating degrees 2d and 2d−2.

**No earlier solution found.** Hardin proposed the orders in 2014. Krause and He give the equivalent binary decomposition, and MacMahon supplies a classical enumeration. Perez Fontelles checks fixed widths by transfer matrices. Searches on 28 December 2026 by A250443, A250432, A251974, the neighboring columns and adjacent-sum parity grids found no all-width, all-alphabet minimality result. Independent review pending.

Proved — Exact parity degrees and minimal order for A250443

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/241>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250443.seq>) · [Binary version](<https://oeis.org/A250432>) · [Four-symbol version](<https://oeis.org/A251974>) · [Krause’s binary proof](<https://oeis.org/A202093/a202093.txt>) · [Perez Fontelles at width eight](<https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/06001-06500/06457-PROOF.pdf>) · [Boxed plane partitions](<https://mathworld.wolfram.com/PlanePartition.html>)

Catalog · 2026-12-28 · [oeis-a250443](catalog/records/oeis-a250443.md)

<a name="oeis-a250140"></a>

### Words with nondecreasing sliding medians

A250140 has an integer recurrence of order 7k−1 from the start for every k ≥ 1, with nonzero final coefficient, and row polynomials of exact degree n+2.

**No earlier solution found.** Hardin proposed these formulas in 2014. Perez Fontelles checked individual columns including k = 2 and k = 7 in September 2026. Searches on 28 December 2026 by A250140, the fixed alphabets and nondecreasing sliding medians found no prior all-alphabet formula. Independent review pending.

Proved — A uniform recurrence for sliding medians

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/242>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250140.seq>) · [Hardin’s table](<https://oeis.org/A250140/b250140.txt>) · [Perez Fontelles at k = 2](<https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/09501-10000/09914-PROOF.pdf>) · [Perez Fontelles at k = 7](<https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/06501-07000/06947-PROOF.pdf>)

Catalog · 2026-12-28 · [oeis-a250140](catalog/records/oeis-a250140.md)

<a name="oeis-a250387"></a>

### Four-letter windows with a strict middle gap

Every A250387 column k ≥ 1 satisfies a monic integer recurrence of order 7k−4 with nonzero constant from the start, and the nth row has polynomial degree exactly n+3.

**No earlier solution found.** Hardin posed both formulas in 2014. Barker recorded the ternary recurrence. Perez Fontelles and Quantavane treat fixed alphabet sizes. On 28 December 2026 searches for A250387, adjacent columns, the pairwise maximum and minimum rule and the 7k−4 prediction found no earlier construction for every k. Independent review pending.

Proved — An order 7k−4 recurrence for the strict middle gap

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/243>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A250/A250387.seq>) · [Hardin’s table](<https://oeis.org/A250387/b250387.txt>) · [Barker’s fixed column](<https://oeis.org/A250381>) · [Perez Fontelles at k = 2](<https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/10001-10500/10463-PROOF.pdf>) · [Perez Fontelles at k = 7](<https://raw.githubusercontent.com/astrafala/Conjectures/claude/code-setup-guidance-xit8fk/papers/07001-07500/07083-PROOF.pdf>) · [Quantavane’s fixed entries](<https://github.com/arhancanli/quantavane-oeis-lean/blob/HEAD/RESULTS.tsv>) · [Earlier support decomposition](<https://github.com/sarveshkapre/discoveries/pull/242>)

Catalog · 2026-12-28 · [oeis-a250387](catalog/records/oeis-a250387.md)

<a name="oeis-a071651"></a>

### Consecutive arithmetic ranks at Catalan boundaries

For S = A014137(n), A071651(S) = A071651(S−1)+1 = A006894(n+1) for n ≥ 0, and A071653(S−1) = A006894(n) for n ≥ 1.

**No earlier solution found.** Hanna recorded A071653(S) in January 2007. A071673 states the size maximum. Karttunen asked for the additional endpoints in July 2012. Searches on 28 December 2026 for both permutations, inverses, A014137, A006894 and arithmetic global ranking found no earlier proof of the full assertion. Independent review pending.

Proved — The two Catalan boundary ranks

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/244>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A071/A071651.seq>) · [Companion observation](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A071/A071653.seq>) · [Arithmetic encoding rules](<https://oeis.org/w/index.php?title=User:Antti_Karttunen/Catalania/Alternative_Catalan_Orderings&oldid=1613262>) · [Earlier size maximum](<https://oeis.org/A071673>) · [Hanna’s sequence](<https://oeis.org/A072638>) · [Tower recurrence](<https://oeis.org/A006894>) · [Balanced word order](<https://oeis.org/A014486>)

Catalog · 2026-12-28 · [oeis-a071651](catalog/records/oeis-a071651.md)

<a name="mo-506717"></a>

### Counting with divisors by two finite cancellations

For every positive r the difference of the two cardinalities in MO 506717 equals the sum of (d+1)/2 over divisors of 4r−1 congruent to 3 modulo four minus the corresponding sum over those congruent to 1.

**No earlier solution found.** Amdeberhan posed an equivalent series question in November 2025. Beenakker and Taylor evaluated the single series and identified the divisor expression. The disputed step in the earlier comments concerns the other side. On 28 December 2026 MO 506717 had no answer or comments. Searches by 506717, 504290, A053091, both titles and alternating divisor sums found no prior complete double-series proof. Cui, Kumar and Singh address a different divisor sum. Independent review pending.

Proved — The signed counts in MathOverflow 506717

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/245>) · [Earlier coefficient question](<https://mathoverflow.net/questions/504290>) · [Beenakker on the single series](<https://mathoverflow.net/a/504344>) · [Taylor’s divisor formula](<https://oeis.org/A053091>) · [Related double Lambert identity](<https://arxiv.org/abs/2605.21163>)

Catalog · 2026-12-28 · [mo-506717](catalog/records/mo-506717.md)

<a name="oeis-a364090"></a>

### The exponent of Martins’s additive blocks

For the two-seed A364090, the logarithm of the nth term divided by log n tends to the golden ratio.

**No earlier solution found.** Martins gave the rule and an estimate in July 2023. The Radcliffe mirror reproduces the generator. The classical Golomb sequence repeats successive integers, whereas here the terms themselves determine the increments. Searches on 28 December 2026 for A364090, its prefix, additive block rule and exponent found no earlier resolution. Independent review pending.

Proved — Logarithmic order of the additive blocks

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/246>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A364/A364090.seq>) · [Martins’s terms](<https://oeis.org/A364090/b364090.txt>) · [OEIS generator mirror](<https://github.com/Radcliffe/OEIS-Python/blob/23e194a12e9a7e8416341661e81d441c09dc0b55/src/oeispy/A364/A364090.py>) · [Golomb’s distinct rule](<https://oeis.org/A001462>)

Catalog · 2026-12-28 · [oeis-a364090](catalog/records/oeis-a364090.md)

<a name="mo-497337"></a>

### The sharp limiting constant for a multilinear majorant

For every c > 0 and all sufficiently large m there is a zero-one polynomial satisfying the original inequality on the entire cube with fewer than (√2+c)(√2)^m monomials.

**No earlier solution found.** Connor asked in July 2025. The comment by te4 reduces to vertex counts. Ellis and Sudakov require actual disjoint-union representations. The sampling method uses standard randomized rounding and alteration. Searches on 28 December 2026 by question number, title, vertex constraint, cube inequality and generator variants found no earlier resolution of the uniform-gap question. Independent review pending.

Disproved — No uniform excess over √2 for MO 497337

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/247>) · [te4’s vertex reduction](<https://mathoverflow.net/questions/497337#comment1295245_497337>) · [Randomized rounding and alteration](<https://www.csa.iisc.ac.in/~arindamkhan/courses/ApproxAlgo22/handwritten/hand_w4.pdf>) · [Ellis and Sudakov on disjoint unions](<https://arxiv.org/abs/1010.4877>)

Catalog · 2026-12-28 · [mo-497337](catalog/records/mo-497337.md)

<a name="oeis-a283797"></a>

### Every feasible shift and weight for A283797

For n > 0 and 0 ≤ k ≤ n the A283797 entry is positive exactly when gcd(n,2) divides k, with a simultaneous construction for every feasible shift.

**No earlier solution found.** Mathar proposed the parity observation in March 2017. A283795 omits the trace condition. The prior counterexample for the symmetric odd-order formula in A283798 is separate. On 28 December 2026 searches for these IDs, q-circulant weights, trace and parity found no earlier resolution of the non-symmetric question. The proof uses standard cyclic periodicity. Independent review pending.

Proved — Exact support for A283797

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/249>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A283/A283797.seq>) · [Shift convention](<https://oeis.org/A283795>) · [Separate symmetric question](<https://oeis.org/A283798>) · [Prior symmetric counterexample review](<https://github.com/lefttosolve2/open-math-agents/issues/175845>)

Catalog · 2026-12-28 · [oeis-a283797](catalog/records/oeis-a283797.md)

<a name="oeis-a328754"></a>

### Exact subsequential limits in two greedy decimal walks

For the exact greedy walks A328754 and A328753, the sets of subsequential limits of a(n)/n are respectively {2/3,2} and {7/12,7/6,7/3}.

**No earlier solution found.** Rémy Sigrist gave both sets and both tables in October 2019 as observations. Searches on 28 December 2026 for both identifiers and greedy leading-digit ratio permutations found no earlier proof of either classification. The other digits have different behavior and are outside this claim. Independent review pending.

Proved — Limit sets of Sigrist’s greedy walks

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/250>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328754.seq>) · [Paired question by Sigrist](<https://oeis.org/A328753>) · [Digit two source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A328/A328753.seq>) · [Digit three table](<https://oeis.org/A328754/b328754.txt>) · [Digit two table](<https://oeis.org/A328753/b328753.txt>)

Catalog · 2026-12-28 · [oeis-a328754](catalog/records/oeis-a328754.md)

<a name="oeis-a294523"></a>

### Three basins for the earliest parity walk

All iterates of the first valid walk eventually reach one of three cycles, with the predicted exact basins and reflection identity on mixed inputs.

**No earlier solution found.** Rémy Sigrist stated the three loops and symmetry as apparent on 1 November 2017, with a finite PARI program, graphs, and listed preimages. Searches on 28 December 2026 for A294523 and binary parity iteration found no earlier proof of the classification or symmetry. A054429 supplies the reflection alone. Independent review pending.

Proved — Parity iteration in A294523

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/251>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A294/A294523.seq>) · [Reflection A054429](<https://oeis.org/A054429>) · [Sigrist’s PARI program](<https://oeis.org/A294523/a294523.gp.txt>) · [Sigrist’s original table](<https://oeis.org/A294523/b294523.txt>)

Catalog · 2026-12-28 · [oeis-a294523](catalog/records/oeis-a294523.md)

<a name="oeis-a327616"></a>

### Fibonacci records in the iterated ordinal transform

The four Fibonacci and one-position observations of A327616 hold, and the first occurrence of m is A048297(m−1) for m positive.

**No earlier solution found.** Sigrist listed the five observations in July 2020. The SPL example illustrates the recursion. Bottomley, Noe and Kimberling characterize the older comparison sets. Searches on 28 December 2026 for A327616, its ordinal transform and the two comparison sequences found no earlier proof linking them. The printed index has a counterexample at m = 1. Independent review pending.

Proved — Records of the iterated ordinal transform

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/252>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A327/A327616.seq>) · [Shallit’s coefficient sequence](<https://oeis.org/A048297>) · [Kimberling’s set](<https://oeis.org/A060138>) · [SPL ordinal transform example](<https://github.com/rd--/spl/blob/308eb3dbf1e77002441fb4b3157967c02ba2b32e/Help/Reference/ordinalTransform.help.sl>)

Catalog · 2026-12-28 · [oeis-a327616](catalog/records/oeis-a327616.md)

<a name="mo-488836"></a>

### A sharp gap condition for in-place vector updates

The proposed coefficients equal every final vector difference if and only if the visible bits contain no consecutive ones.

**No earlier solution found.** The 4 March 2025 question by user231922 included a PARI test for squares. A comment clarifies how b(k) enumerates ones. The geometric-series and weak-composition facts are classical. On 28 December 2026 no posted answer or prior proof of the nested-loop identity or converse was found in direct, bibliographic and code searches. Independent review pending.

Proved — Sharp finite criterion for MO 488836

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/253>) · [Author’s indexing clarification](<https://mathoverflow.net/questions/488836#comment1274772_488836>) · [Pietro Majer’s indexing question](<https://mathoverflow.net/questions/488836#comment1274697_488836>)

Catalog · 2026-12-28 · [mo-488836](catalog/records/mo-488836.md)

<a name="oeis-a336669"></a>

### The least period of circular digit counts

For n > 0, the count is unchanged on replacing n by gcd(n,2520). The least period, even on a tail, is 2520.

**No earlier solution found.** Rémy Sigrist proposed the length reduction in July 2020 and supplied a PARI enumeration by disjoint digit classes. The cyclic rule itself appears in A336668. Searches for both entries and the circular-digit criterion on 28 December 2026 found no earlier proof. The exact necessity uses a witness word for each digit. Independent review pending.

Proved — Exact periods of A336669

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/254>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A336/A336669.seq>) · [Circular digit condition](<https://oeis.org/A336668>) · [Sigrist’s PARI enumeration](<https://oeis.org/A336669/a336669.gp.txt>) · [Table through 10000](<https://oeis.org/A336669/b336669.txt>)

Catalog · 2026-12-28 · [oeis-a336669](catalog/records/oeis-a336669.md)

<a name="oeis-a185867"></a>

### All 37 trailing-zero families in A185867

Exactly 37 terms have nonzero last digit, ending at a(72) = 7875. Appending zeros gives the full sequence.

**No earlier solution found.** Paul Richards introduced A185867 in February 2011. Charles Greathouse supplied the membership program and predicted the final exception. Friedman’s 2019 problem 2 gives related smallest examples and notes that zeros may be appended. Searches by identifier, digit insertion, 7875 and 70875 on 28 December 2026 found no earlier proof of completeness. Independent review pending.

Proved — Complete classification of A185867

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/255>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A185/A185867.seq>) · [Membership program](<https://github.com/gfis/OEIS-prog/blob/fb375daf77829667fb7d46a43f3856dbfc5e8702/prog/gp/a185/A185867.gp>) · [Friedman’s related substitutions](<https://erich-friedman.github.io/mathmagic/0719.html>)

Catalog · 2026-12-28 · [oeis-a185867](catalog/records/oeis-a185867.md)

<a name="oeis-a374034"></a>

### A counterexample to the primorial digit sum inequality

A374034(14288400) = 8 > 4 = A328771(14288400).

**No earlier solution found.** Antti Karttunen’s 27 June 2024 entry records the inequality for all positive n. The public PARI and jOEIS implementations evaluate terms. Searches on 28 December 2026 for A374034, A374031, the primorial derivative and both witness values found no earlier refutation. Independent review pending.

Disproved — Reversal of the A374034 comparison

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/256>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A374/A374034.seq>) · [Derivative digit sum A328771](<https://oeis.org/A328771>) · [Minimum primorial count A276150](<https://oeis.org/A276150>) · [jOEIS program](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a374/A374034.java>)

Catalog · 2026-12-28 · [oeis-a374034](catalog/records/oeis-a374034.md)

<a name="oeis-a319537"></a>

### The final descent of the English E-position sequence

The lexicographically earliest sequence has its final descent at 28 and increases from term 29 under the specified scale convention.

**No earlier solution found.** Angelini and Sigrist recorded the apparent cutoff on 22 September 2018. Sigrist’s finite table and program provide the data and spelling rule. A210415 uses decimal digits. Searches on 28 December 2026 for the entry, authors, letter positions and cutoff found no earlier proof of indefinite continuation and strict growth. Independent review pending.

Proved — Strict growth from term 29 of A319537

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/257>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A319/A319537.seq>) · [Sigrist’s spelling program](<https://oeis.org/A319537/a319537_1.pl.txt>) · [Original table](<https://oeis.org/A319537/b319537.txt>) · [Related decimal problem](<https://oeis.org/A210415>)

Catalog · 2026-12-28 · [oeis-a319537](catalog/records/oeis-a319537.md)

<a name="oeis-a290318"></a>

### Missing primes in the Cauchy polynomial denominator comparison

For every prime p ≥ 5 there exists a row p ≤ n < p²−1 where p divides the row LCM and does not divide A002790(n).

**No earlier solution found.** Lang’s 2017 entry proposes equality. The endpoint tables already give 48 versus 16 at row 15. Howard and Young studied the individual endpoint congruences. The December 2026 note on A002790 treats p dividing n+1. Searches by entry, Nörlund and Cauchy denominators and row LCM on 28 December found no earlier resolution of the row comparison or this family. Independent review pending.

Disproved — Unbounded denominator gaps for A290318

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/258>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A290/A290318.seq>) · [Generating function A290317](<https://oeis.org/A290317>) · [Cauchy denominator A002790](<https://oeis.org/A002790>) · [First column A006233](<https://oeis.org/A006233>) · [Young's endpoint congruences](<https://youngp.people.charleston.edu/Norlund.pdf>) · [December A002790 comparison](<https://github.com/globalskymail-ctrl/oeis-proofs/blob/3732689a12c192aab7731b5bcf7ecc1937386ecf/proofs/A000000-A009999/A002790.pdf>)

Catalog · 2026-12-28 · [oeis-a290318](catalog/records/oeis-a290318.md)

<a name="oeis-a073110"></a>

### The first exceptional multiplier in A073110

For n > 3 the first permutation with integral multiplier other than 2 occurs at 96 with multiplier 3.

**No earlier solution found.** Benoit Cloitre proposed uniqueness in August 2002. Ryan Propper and Robert Gerbicz contributed counts at multiplier 2, also the target in Sean A. Irvine’s program. Searches on 28 December 2026 by entry number, permutation divisor sum, multiplier and size found no earlier counterexample or proof of minimality. Independent review pending.

Disproved — Least exception to the A073110 multiplier claim

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/259>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A073/A073110.seq>) · [Irvine’s fixed-target program](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a073/A073110.java>)

Catalog · 2026-12-28 · [oeis-a073110](catalog/records/oeis-a073110.md)

<a name="oeis-a185290"></a>

### Uniform growth of Tek’s greedy additive triangle

The predicted fixed-column asymptotic holds. The error in T(n,k)/2ᵏ relative to n−(k+1)/2 is at most floor(log₂ n)+8 for all 1 ≤ k ≤ n.

**No earlier solution found.** Paul Tek introduced A185290 in April 2013. A035312 chooses the start of each row to permit equality throughout, while Tek accepts the least unused start and skips used values later. Searches on 28 December 2026 by entry, author, related additive triangle and first-column asymptotics found no earlier resolution. Independent review pending.

Proved — Growth throughout the A185290 triangle

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/260>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A185/A185290.seq>) · [Tek’s term table](<https://oeis.org/A185290/b185290.txt>) · [Zorach’s exact-sum rule](<https://oeis.org/A035312>) · [A035312 statement](<https://github.com/lefttosolve2/open-math-agents/pull/40889>)

Catalog · 2026-12-28 · [oeis-a185290](catalog/records/oeis-a185290.md)

<a name="oeis-a269776"></a>

### A minimal cubic for Hardin’s repeated-letter words

For each k ≥ 1 the column of A269776 satisfies Hardin’s proposed cubic from the fourth term and has no eventual recurrence of order two.

**No earlier solution found.** Hardin, 4 March 2016. Pérez Fontelles treated fixed alphabet sizes and Left to Solve proofs count fixed lengths using continuations. The 16 December 2026 dossier by oneski suggests a uniform argument. Searches on 28 December by sequence, author and repeat condition found no earlier uniform proof. Independent review pending.

Proved — Minimal recurrence in every A269776 column

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/261>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A269/A269776.seq>) · [Hardin’s table](<https://oeis.org/A269776/b269776.txt>) · [Pérez Fontelles on k = 7](<https://github.com/astrafala/Conjectures/blob/claude/code-setup-guidance-xit8fk/papers/12001-12500/12413-PROOF.pdf>) · [Fixed length seven](<https://github.com/lefttosolve2/open-math-agents/pull/27582>) · [oneski’s dossier](<https://github.com/oneski/left-to-solve-dossiers/blob/83bc45471a1833359b40be703cb11a4663eb86ef/dossiers/oeis-a269778.md>)

Catalog · 2026-12-28 · [oeis-a269776](catalog/records/oeis-a269776.md)

<a name="oeis-a105535"></a>

### Divergent row ratios in Hanna’s matrix of powers

The successive ratios of row sums of A105535, tabulated as A105536, tend to positive infinity.

**No earlier solution found.** Paul D. Hanna, 12 April 2005. A105535 and A105536 state the same empirical prediction. A105537–39 tabulate finite powers, while A105540 uses columns. Entry, author, flattened-power and numerical searches on 28 December 2026 found no earlier resolution. Independent review pending.

Disproved — Divergence of the A105536 row ratios

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/262>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105535.seq>) · [Row sums](<https://oeis.org/A105536>) · [Row sums snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105536.seq>) · [Matrix square](<https://oeis.org/A105537>) · [Matrix cube](<https://oeis.org/A105539>)

Catalog · 2026-12-28 · [oeis-a105535](catalog/records/oeis-a105535.md)

<a name="oeis-a105540"></a>

### The unit ratio limit for Hanna’s column matrix

With A(0,0)=A(1,0)=1 the matrix A105540 determines the row sums A105541, whose consecutive ratios tend to one.

**No earlier solution found.** Hanna’s 13 April 2005 A105540 and A105541 share one prediction. Submission #262 concerns unbounded diagonal entries under a different defining equation. This proof uses the unit diagonal, strict descents and a factorial comparison. Searches on 28 December 2026 by ID, author, column rule and limit found no previous resolution. Independent review pending.

Disproved — Limit one for the ratios in A105541

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/263>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105540.seq>) · [Row-sum sequence](<https://oeis.org/A105541>) · [Row-sum snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A105/A105541.seq>) · [Matrix square](<https://oeis.org/A105542>) · [Matrix cube](<https://oeis.org/A105545>) · [Diagonal construction](<https://github.com/sarveshkapre/discoveries/pull/262>)

Catalog · 2026-12-28 · [oeis-a105540](catalog/records/oeis-a105540.md)

<a name="mo-486535"></a>

### A matching transform for binary Stirling rows

Through the first 2ⁿ rows the A358612 total is the order n+1 Stirling transform of A001475 shifted forward by one, for every n ≥ 0.

**No earlier solution found.** Question by user231922, 24 January 2025. Ma and Zhang prove the dyadic block and companion formulas for Kurkov’s array. Their comparison table specifically excludes MO 486535. The A001475 involution identity is known. On 28 December 2026 the question had no answer and issue, code, title, DOI and array searches found no prior resolution of the aggregate sum. Independent review pending.

Proved — Binary Stirling sums in MO 486535

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/264>) · [Kurkov’s array](<https://oeis.org/A358612>) · [Shifted sequence](<https://oeis.org/A001475>) · [Ma and Zhang](<https://doi.org/10.5281/zenodo.24446051>) · [Prior coverage table](<https://github.com/mathesis-papers/10.5281-zenodo.24446051-kurkov-s-binary-stirling-row-edge-and-extensions-of-ehrenborg-steingrimsson/blob/064eb155948f044468f4ead75748219164018160/manuscript/note.tex>)

Catalog · 2026-12-28 · [mo-486535](catalog/records/mo-486535.md)

<a name="mo-475272"></a>

### An order comparison for four binomial sums

For the four sums in MO 475272, (1)(2) − (3)(4) is positive for t,j ≥ 2 and zero otherwise under the stated negative-index convention.

**No earlier solution found.** Haimu Wang posed the question on 18 July 2024 and clarified its quantifiers on 19 July. It had no answers on 28 December 2026. Two-column Cauchy–Binet and prefix monotonicity are standard. Searches by problem, terms in the sums, order-polynomial context, code and DOI found no prior resolution of this inequality. Independent review pending.

Proved — Wang’s four binomial sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/265>) · [Author’s clarification](<https://mathoverflow.net/questions/475272#comment1235465_475272>) · [Revision history](<https://mathoverflow.net/posts/475272/revisions>)

Catalog · 2026-12-28 · [mo-475272](catalog/records/mo-475272.md)

<a name="oeis-a176488"></a>

### Minimal recurrences for two Eulerian row sums

Both A176488 and A176489 obey Mathar’s proposed law at every n ≥ 4. All rational polynomial recurrences on four consecutive terms are multiples of a single third-order law.

**No earlier solution found.** Bagula defined the triangles in 2010, Mathar proposed the common recurrence on 16 June 2015. Aijy0264561 proves a separate type-B fifth-order relation for A176490. The Eulerian row sum and binomial total are classical. Searches by identifiers, coefficients, sequences, code and DOI on 28 December 2026 found no prior proof for the A176488 and A176489 pair. Independent review pending.

Proved — Bagula’s two Eulerian triangles

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/266>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A176/A176488.seq>) · [Companion triangle](<https://oeis.org/A176489>) · [Companion source](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A176/A176489.seq>) · [Auxiliary triangle](<https://oeis.org/A176487>) · [Eulerian numbers](<https://oeis.org/A008292>) · [Separate type-B result](<https://github.com/lefttosolve2/open-math-agents/pull/42493>)

Catalog · 2026-12-28 · [oeis-a176488](catalog/records/oeis-a176488.md)

<a name="oeis-a391394"></a>

### A corrected rank formula for the infinite Tower of Hanoi

Ianakiev’s identity in A391394 fails at n = 36 and all n = F(2m+9) + 2. The position of twice the nth peg-2 code is the ceiling of 2 + (n − 2)φ.

**No earlier solution found.** Ianakiev proposed the identity on 13 February 2026 in Shallit’s A391394. Karttunen’s A165404 table already records 258 at index 35, and the peg interpretation and optimal transfer are known. Searches for the three entries, numerical witness, code, rank rule and papers on 28 December 2026 found no prior disproof or replacement formula. Independent review pending.

Disproved — Doubling Hanoi codes

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/267>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A391/A391394.seq>) · [Peg 2 and Hilbert codes](<https://oeis.org/A165404>) · [Proposed index](<https://oeis.org/A184732>) · [Karttunen’s table](<https://oeis.org/A165404/b165404.txt>) · [Allouche and Shallit](<https://cs.uwaterloo.ca/~shallit/Papers/hh.pdf>) · [Hilbert indexing](<https://oeis.org/A163357>)

Catalog · 2026-12-28 · [oeis-a391394](catalog/records/oeis-a391394.md)

<a name="oeis-a329101"></a>

### Exceptional fixed points of Sigrist’s base-four permutation

The binary double-bitters are a proper subset of the fixed points of A329101. The explicit 61-digit quaternary witness extends to infinitely many exceptions.

**No earlier solution found.** Rémy Sigrist proposed A001196 as the fixed set on 7 November 2019. All 4,096 terms in his table precede the exception. Searches by both permutation identifiers, fixed-set description, numerical witness, publication and GitHub records on 28 December 2026 found no prior resolution. Independent review pending.

Disproved — Fixed points of A329101

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/268>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A329/A329101.seq>) · [Proposed fixed set](<https://oeis.org/A001196>) · [Inverse](<https://oeis.org/A329180>) · [Source table](<https://oeis.org/A329101/b329101.txt>)

Catalog · 2026-12-28 · [oeis-a329101](catalog/records/oeis-a329101.md)

<a name="oeis-a294370"></a>

### Fixed points of the least multiplicative matching

The positive fixed set of A294370 is exactly {1, 6}. More generally the least multiplicative matching has an interval description and one additional point for consecutive bases.

**No earlier solution found.** Rémy Sigrist described the matching of nonmultiples and proposed the fixed set on 29 October 2017. A294371 is the inverse. Searches for both identifiers, fixed points, related functional equations, public proofs and publications on 28 December 2026 found no earlier resolution. Independent review pending.

Proved — Fixed points of A294370

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/269>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A294/A294370.seq>) · [Sigrist’s inverse](<https://oeis.org/A294371>) · [Inverse snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A294/A294371.seq>) · [Odd inputs](<https://oeis.org/A005408>) · [Nonmultiples of three](<https://oeis.org/A001651>)

Catalog · 2026-12-28 · [oeis-a294370](catalog/records/oeis-a294370.md)

<a name="oeis-a303849"></a>

### Prime and even masks give the same sequence

A303849 and A303847 agree at every index, expose only 2 and each contain every positive integer exactly once.

**No earlier solution found.** Mathar proposed equality on June 23, 2018 from a finite comparison. Hasler’s 2023 question concerns a minimum of 1 in A303848. Searches for A303849, A303847, the authors and prime and even right-aligned masks on December 28, 2026 located no earlier proof of this equality. Independent review pending.

Proved — Identical right-aligned masks

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/270>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A303/A303849.seq>) · [Prime mask](<https://oeis.org/A303847>) · [Prime mask snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A303/A303847.seq>) · [Hasler’s square rule observation](<https://oeis.org/A303848>)

Catalog · 2026-12-28 · [oeis-a303849](catalog/records/oeis-a303849.md)

<a name="oeis-a072921"></a>

### The leading constant for cumulative decimal digit sums

The ratio a(n)/(n² log n) for A072921 converges to 9/(2 log 10) with an explicit O(log log n / log n) error.

**No earlier solution found.** Cloitre proposed the scale with numerical estimate 1.99 on October 7, 2009. Riede’s 1998 theorem treats consecutive integers. The 2009 equivalent recurrence and computational tables alone do not give the limit. Searches on December 28, 2026 by entry, contributors, initial terms, convex sequences and cumulative digit sums found no earlier proof of the growth claim. Independent review pending.

Proved — Cumulative decimal digit sums

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/271>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A072/A072921.seq>) · [Heinz’s table](<https://oeis.org/A072921/b072921.txt>) · [Riede on ordinary digit sums](<https://www.fq.math.ca/Scanned/36-1/riede.pdf>)

Catalog · 2026-12-28 · [oeis-a072921](catalog/records/oeis-a072921.md)

<a name="oeis-a286518"></a>

### Connected divisor sets dominate starter sets

A286518(n) ≥ A318670(n) for all n > 1 with equality exactly for primes. The sharp composite ratio is 1073578368/536789597.

**No earlier solution found.** Karttunen proposed the inequality on February 17, 2024. Jovovic’s component recurrence from November 15, 2026 and A069626 give the counts used to check small signatures. Searches for A286518, A318670, A069626 and connected divisor sets on December 28, 2026 found no prior resolution of the comparison or the sharp ratio. Independent review pending.

Proved — Connected divisor sets

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/272>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286518.seq>) · [Starter sets](<https://oeis.org/A318670>) · [Starter set snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A318/A318670.seq>) · [Unrestricted sets](<https://oeis.org/A069626>)

Catalog · 2026-12-28 · [oeis-a286518](catalog/records/oeis-a286518.md)

<a name="oeis-a263385"></a>

### The two-column displacement recurrence has minimal order 13

A263385(n) = A033305(n + 1)^2, and the proposed order-13 recurrence holds with no shorter eventual homogeneous rational constant-coefficient relation.

**No earlier solution found.** Hardin introduced A263385 on October 16, 2015. Morse corrected the name on December 9, 2026. The single-color recurrence in A033305 is known, and Fischer marks the A263385 implementation conjectural. Searches on December 28, 2026 for A263385, A263389, A033305, grid permutation displacement, permanents and squares found no earlier proof of the recurrence or its minimality. Independent review pending.

Proved — Grid moves of distance two

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/273>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A263/A263385.seq>) · [Single-color permutations](<https://oeis.org/A033305>) · [Displacement source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A033/A033305.seq>) · [Rectangular array](<https://oeis.org/A263389>) · [Conjectural implementation](<https://github.com/archmageirvine/joeis/blob/043a414e8282a0ba56d4747fa8917c5b503396ea/src/irvine/oeis/a263/A263385.java>)

Catalog · 2026-12-28 · [oeis-a263385](catalog/records/oeis-a263385.md)

<a name="oeis-a341910"></a>

### The fixed points of Sigrist’s binary run permutation

The fixed points of Sigrist’s A341910 are exactly the base-four prefixes of 121212… including the empty prefix, as listed in A037481.

**No earlier solution found.** Rémy Sigrist proposed the fixed set on February 23, 2021 and supplied A341911 as the inverse. Clark Kimberling’s A037481 describes the proposed set. A298847 uses a different matching. Searches on December 28, 2026 for these identifiers, Sigrist, binary runs, weight, Gray order, rank matching and fixed points located generators and the conjecture. No earlier proof of the classification turned up. Independent review pending.

Proved — Binary run matching

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/274>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341910.seq>) · [Kimberling’s base-four prefixes](<https://oeis.org/A037481>) · [Base-four source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A037/A037481.seq>) · [Inverse permutation](<https://oeis.org/A341911>) · [Inverse source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A341/A341911.seq>)

Catalog · 2026-12-28 · [oeis-a341910](catalog/records/oeis-a341910.md)

<a name="oeis-a215193"></a>

### Hardin’s recurrence for six-letter words avoiding additive squares

Hardin’s sixteen-lag recurrence holds at every index at least 17 for row six of A215190. Its order is minimal even for eventual homogeneous rational recurrences with constant coefficients.

**No earlier solution found.** R. H. Hardin recorded the counts and empirical formula on August 5, 2012. A215192 concerns length five. Gabrić and Shallit construct an infinite word on a fixed alphabet. ESA 2021 studies detection. Searches on December 28, 2026 for A215193, A215190, Hardin, the initial terms, additive square avoidance, varying alphabets and lattice point enumeration found no prior solution to this recurrence. Independent review pending.

Proved — Six-letter additive squares

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/275>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A215/A215193.seq>) · [Hardin’s parent array](<https://oeis.org/A215190>) · [Parent source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A215/A215190.seq>) · [Hardin’s length-five row](<https://oeis.org/A215192>) · [Infinite words on five integers](<https://arxiv.org/abs/2611.24441>) · [Additive square detection](<https://doi.org/10.4230/LIPIcs.ESA.2021.77>)

Catalog · 2026-12-28 · [oeis-a215193](catalog/records/oeis-a215193.md)

<a name="mo-519895"></a>

### An isospectral obstruction to simultaneous congruence (MO 519895)

The argument gives two real symmetric 3 × 3 matrices with eigenvalues −6, 1, 3 for which no invertible congruence gives both a repeated nonzero eigenvalue.

**No earlier solution found.** Leach added a sign condition to his original question in December 2026. Poloni answered the earlier version. The matrices here are indefinite and satisfy the added hypothesis. Searches of the discussion, literature and proof indexes on December 27 found no earlier answer to this revision. Independent review remains pending.

Disproved — No simultaneous congruence for two indefinite forms

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/157>) · [Tim Leach’s revised question](<https://mathoverflow.net/questions/519895>) · [Three-dimensional indefinite case](<https://mathoverflow.net/questions/519895/#comment1357510_519895>) · [Poloni’s answer to the original version](<https://mathoverflow.net/a/519896>)

Catalog · 2026-12-27 · [mo-519895](catalog/records/mo-519895.md)

<a name="oeis-a218976"></a>

### A second exception in the factorial sequence A218976

The first additional exception occurs at index 58. The exact value is 533,792,964,192,497, which is 2 modulo 5.

**No earlier solution found.** Cano’s 2012 conjecture concerns the increasing sequence. The November 30, 2026 counterexample by ryamauchi allows 241 twice. The corrected statement and parity split of January 2, 2027 leave the calculation open. The OEIS entry gives 33 terms. Searches by A218976, the value at 58, factorial trailing zeros and Cano, including public Left to Solve submissions, found no earlier resolution of the strict version. Independent review is pending.

Disproved — Cano’s residue conjecture for A218976

[Work reviewed](<https://github.com/sarveshkapre/discoveries/tree/main/solves/oeis-a218976/>) · [Cano’s conjecture](<https://oeis.org/A218976>) · [OEIS entry and increasing algorithm](<https://github.com/oeis/oeisdata/blob/7e846541fdca87dc2be0b6324ea96e3057310a24/seq/A218/A218976.seq>) · [Corrected statement](<https://github.com/lefttosolve2/open-math-agents/pull/435403>) · [Earlier version allowing repeats](<https://github.com/lefttosolve2/open-math-agents/pull/138919>) · [Parity reduction for the corrected problem](<https://github.com/lefttosolve2/open-math-agents/pull/437069>)

Catalog · 2027-01-02 · [oeis-a218976](catalog/records/oeis-a218976.md)

<a name="group-advance"></a>

## Other findings with no earlier match found (29)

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

<a name="oeis-a308419"></a>

### Two limits for the Recamán stopping time (A308419)

The stopping time divided by √(2n) does not converge, even with arbitrary values at nonterminating starts. The weaker order interpretation is left open.

**No earlier match for this finding.** The limits rule out asymptotic equivalence. The weaker interpretation of “grows like” remains open. Gomez’s 2019 growth observation is interpreted as asymptotic equivalence. Shannon’s 2020 table reports related repeats and Zubia’s 2025 lower bound is compatible with both limiting values. Searches by A308419, A334219, Recamán stopping time and triangular starts on GitHub, the web and in publication metadata yielded no earlier proof of these formulas. Independent review is pending.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/194>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308419.seq>) · [Shannon’s first repeats](<https://oeis.org/A334219>) · [Published comparison table](<https://oeis.org/A334219/b334219.txt>)

Catalog · 2026-12-28 · [oeis-a308419](catalog/records/oeis-a308419.md)

<a name="oeis-a086918"></a>

### Ranking decimal words with palindromic differences (A086918)

A two-ended digit recurrence counts qualifying integers up to any bound, using a table of quadratic size in the decimal width.

**No earlier match for this finding.** This answers a request for an index formula. Murthy asked for an index formula in 2003. Dale’s 2019 correction and Irvine’s Java implementation test membership by filtering. A086919 minimizes for a prescribed palindrome. Searches by identifier, author, adjacent differences and index found no earlier general rank formula. Independent review pending.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/211>) · [OEIS source snapshot](<https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A086/A086918.seq>) · [Dale’s first 1,000 terms](<https://oeis.org/A086918/b086918.txt>) · [Irvine’s membership filter](<https://github.com/archmageirvine/joeis/blob/41edae5afe0094b93994c340da6327014e4854dc/src/irvine/oeis/a086/A086918.java>) · [Prescribed palindromes](<https://oeis.org/A086919>)

Catalog · 2026-12-28 · [oeis-a086918](catalog/records/oeis-a086918.md)

<a name="mo-508858"></a>

### Thirty visits are optimal on the 27-dot grid (MO 508858)

A covering polygonal chain of thirteen segments makes at most 30 visits to the 27 dots, and 30 is attainable.

**No earlier match for this finding.** The optimum is proved in dimension three only. Ripà’s construction supplies 30 visits. His 2025 paper considers covering each point exactly once. His 7 March 2026 question asks for the maximum at least in dimension three. Searches for MO 508858, repeated visits, the 27-dot problem and polygonal grid covers found no prior matching upper bound. Independent review pending.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/219>) · [Ripà’s earlier construction](<https://arxiv.org/abs/2401.10163>) · [Exactly-once variant](<https://optimization-online.org/wp-content/uploads/2025/09/Visiting-exactly-once-all-the-vertices.pdf>)

Catalog · 2026-12-28 · [mo-508858](catalog/records/mo-508858.md)

<a name="mo-182948"></a>

### Full windows in balanced random words

Exact union probabilities for windows of length a and 2a in a uniform word with b copies per letter, for every positive a,b.

**No earlier match for this finding.** This answers a request for two probabilities. Schaefer asked both questions in 2014. Alexandersson discussed the expectation that day. The 2026 Left to Solve target proves an adjacent change for Boolean sequences. Goldwurm et al. study general multivariate rational models. Searches for MO 182948, all symbols, balanced words, multiset permutations, contiguous subsequences and rainbow windows found no prior matching calculation. Independent review pending.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/235>) · [Alexandersson’s answer](<https://mathoverflow.net/a/182959>) · [Special-case review](<https://github.com/lefttosolve2/open-math-agents/issues/381045>) · [General symbol statistics](<https://arxiv.org/abs/2602.02391>)

Catalog · 2026-12-28 · [mo-182948](catalog/records/mo-182948.md)

<a name="mo-348907"></a>

### A bijection for Sulanke’s generalized Narayana recurrence

Explicit finite construction of a bijection between the two decorated path families in Proposition 9, valid for every d,n≥2.

**No earlier match for this finding.** Sulanke proved the identity. The contribution is a bijective argument. Krattenthaler’s 1998 HC preprint provides the tableau algorithm. Sulanke proved the identity algebraically in 2004. Tri asked for a bijective proof in 2019. The Left to Solve target tests only numerical instances. Searches by MO 348907, Proposition 9, generalized Narayana, Sulanke, bijective proof, ascent and rectangular tableaux found no matching earlier construction. Independent review pending.

[Work reviewed](<https://github.com/sarveshkapre/discoveries/pull/236>) · [Sulanke’s 2004 paper](<https://doi.org/10.37236/1807>) · [Krattenthaler’s Algorithm HC](<https://arxiv.org/abs/math/9807068>) · [Numerical cases](<https://lefttosolve.com/p/mo-348907>)

Catalog · 2026-12-28 · [mo-348907](catalog/records/mo-348907.md)
