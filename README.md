# Discoveries

An open record of AI-assisted scientific discoveries, mathematical proofs, counterexamples and novel research results, with reproducible evidence.

Sarvesh Kapre’s research in mathematics, cryptography, computational complexity and language-model measurement. The [discoveries ledger](https://sarveshkapre.com/discoveries/) gives the exact mathematical claims and distinguishes established results, merged formal statements awaiting comparison with the original question, and preliminary findings. The [full catalog](catalog/) also records improvements, formalizations of existing results, replications and corrections.

[Lean source index](catalog/lean.md) · [Unmerged Lean submissions](catalog/unmerged-lean.md) · [Research timeline](catalog/timeline.md) · [Software contribution history](catalog/software-history.md) · [Verification standard](CONTRIBUTING.md)

## Research by discipline

[Mathematics](catalog/mathematics.md) · [Cryptography](catalog/cryptography.md) · [Complexity](catalog/complexity.md) · [Engineering](catalog/engineering.md)

| Research record | Evidence and status |
| --- | --- |
| [Three-by-three bipartite matching](catalog/records/pnp-guide-matching-three.md) | Two exhaustive searches establish the 14-gate minimum. Lean checks the construction and elimination lemmas. |
| [Classical presampling against quantum queries](catalog/records/crypto-0056.md) | A submitted argument addresses every finite oracle alphabet. The Crypto Conjura PR is open. |
| [Public-seed leftover hash lemma](catalog/records/crypto-0004.md) | A Lean formalization of an existing result. The catalog records its prior source and review status. |
| [Seven-person circle](catalog/records/circle-proper-projections.md) | Every proper projection of the symmetric 50/33 profile has a binary linear realization. Any separating entropy inequality must involve the secret and all seven shares. The unrestricted infimum remains open. |
| [Model Atlas](catalog/records/atlas-candidate-vs-free.md) | Across 35 measured comparisons, the correct candidate beat its foil in every case. Free generation answered 32 correctly. |

## Paper showcase

<table>
<tr>
<td width="50%" valign="top">
<a href="solves/colored-partition-valuations/paper.pdf"><img src="solves/colored-partition-valuations/preview.png" alt="First page of Ulas–Żmija’s partition conjectures" width="480"></a>
<p><strong><a href="solves/colored-partition-valuations/">Ulas–Żmija’s partition conjectures</a></strong><br>Conjecture 6.6 holds for positive color counts, with positive indices in part (5). A family of counterexamples refutes Conjecture 6.5.</p>
<a href="solves/colored-partition-valuations/paper.pdf">Paper</a> · <a href="solves/colored-partition-valuations/proof/Solution.lean">Lean</a> · <a href="solves/colored-partition-valuations/verification.md">Verification</a>
</td>
<td width="50%" valign="top">
<a href="solves/exact-dilation-valuations/paper.pdf"><img src="solves/exact-dilation-valuations/preview.png" alt="First page of Exact dilation valuations" width="480"></a>
<p><strong><a href="solves/exact-dilation-valuations/">Exact dilation valuations</a></strong><br>The even-color prediction in Conjecture 5.5 holds. Seven colors give counterexamples to Conjecture 5.6.</p>
<a href="solves/exact-dilation-valuations/paper.pdf">Paper</a> · <a href="solves/exact-dilation-valuations/proof/Solution.lean">Lean</a> · <a href="solves/exact-dilation-valuations/verification.md">Verification</a>
</td>
</tr>
<tr>
<td width="50%" valign="top">
<a href="solves/initial-permutable-words/paper.pdf"><img src="solves/initial-permutable-words/preview.png" alt="First page of Initial-permutable binary words" width="480"></a>
<p><strong><a href="solves/initial-permutable-words/">Initial-permutable binary words</a></strong><br>The successive ratios of A297789 have no limit. Every term after the fourth is odd. The ratio proof uses Li-yao Xia’s earlier dyadic identity.</p>
<a href="solves/initial-permutable-words/paper.pdf">Paper</a> · <a href="solves/initial-permutable-words/proof/Solution.lean">Lean</a> · <a href="solves/initial-permutable-words/verification.md">Verification</a>
</td>
<td width="50%" valign="top">
<a href="solves/eight-positive-roots/paper.pdf"><img src="solves/eight-positive-roots/preview.png" alt="First page of Eight positive roots" width="480"></a>
<p><strong><a href="solves/eight-positive-roots/">Eight positive roots</a></strong><br>A nonzero 1 + fg has at most eight distinct positive roots when each factor has at most three terms. Hedanbaomi’s earlier construction attains eight.</p>
<a href="solves/eight-positive-roots/paper.pdf">Paper</a> · <a href="solves/eight-positive-roots/proof/Solution.lean">Lean</a> · <a href="solves/eight-positive-roots/verification.md">Verification</a>
</td>
</tr>
</table>

## Counterexamples and circuit bounds

| Question | Result | Evidence |
| --- | --- | --- |
| [Exley’s trihexagonal shell](solves/trihexagonal-shell/) | A connected shell of 23 tiles encloses 31, exceeding the proposed maximum of 29. The optimum remains open. | [Witness](solves/trihexagonal-shell/enclosure.svg) · [Lean](solves/trihexagonal-shell/Shell.lean) |
| [Three-by-three perfect matching](solves/matching-three/) | Fourteen binary AND/OR gates are necessary and sufficient. Two finite enumerations establish the lower bound. Lean checks the upper bound and parts of the elimination argument. | [Argument](solves/matching-three/source/README.md) · [First verifier](solves/matching-three/source/verify.py) · [Second verifier](solves/matching-three/source/independent.py) |
| [Exact counts for table circuits](solves/table-circuits/) | A copy theorem gives exact minima on 104 posted instances. An explicit family needs 2n circuit gates and 3n − 3 formula gates for every n ≥ 3. | [Proofs](solves/table-circuits/source/proofs/) · [Instance data](solves/table-circuits/source/data/) |

## The full record

The December 5, 2026 catalog indexes **223 distinct contribution records**. The December 4 submission snapshot covers [173 community pull requests](catalog/submissions.md). Of those PRs, 78 merged, [65 remained open](catalog/unmerged-lean.md#open-submissions) and 30 closed without merging. The open submissions comprise 54 in Crypto Conjura and 11 in Left to Solve. The four papers above have **16 named formal statements** in Palomar. These figures count different things. For example, the 104 circuit instances follow from one copy theorem. Huber’s row-35 counterexample is recorded as a replication because an earlier computation already refuted the identity. [Huber record](catalog/records/lts-a397551.md)

Each catalog entry identifies the original problem, conclusion, evidence, date and public review status. Open cryptographic submissions, partial bounds, formalizations, literature corrections and closed attempts remain available in the catalog. The [Lean source index](catalog/lean.md) and [unmerged submission index](catalog/unmerged-lean.md) cover 267 archived Lean files across the featured packages and community work. Of 160 Lean source URLs cited by the catalog, 153 have byte-matched local copies. Six remain linked upstream because redistribution terms were unconfirmed, and one is an upstream definition with no confirmed contribution by Kapre.

## Reproduction

Run `python3 scripts/verify.py` to check the catalog, source references, Git blob IDs and artifact hashes. Each featured package gives its mathematical replay instructions and identifies what was checked. To compile an individual Lean snapshot, use its recorded upstream revision, file path and project toolchain. The [publication standard](CONTRIBUTING.md) explains how to add or correct a result.
