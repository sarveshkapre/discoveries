# Solved Conjectures

A proof archive by Sarvesh Kapre. Each featured result starts with the original question, states exactly what was established, and links to the evidence and prior work. The papers, proof sources and verification records can be read directly in this repository.

[Contribution catalog](catalog/) · [Research timeline](catalog/timeline.md) · [Community submissions](catalog/submissions.md) · [Verification standard](CONTRIBUTING.md)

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

The December 4, 2026 snapshot indexes **206 distinct contribution records** and **173 community pull requests**, including **78 merges**. The four papers above have **16 named formal statements** in Palomar. These figures count different things. For example, the 104 circuit instances follow from one copy theorem. Huber’s row-35 counterexample is recorded as a replication because an earlier computation already refuted the identity. [Huber record](catalog/records/lts-a397551.md)

[Mathematics](catalog/mathematics.md) · [Cryptography](catalog/cryptography.md) · [Complexity](catalog/complexity.md) · [Engineering](catalog/engineering.md)

Each catalog entry identifies the original problem, conclusion, evidence, date and public review status. Open cryptographic submissions, partial bounds, formalizations, literature corrections and closed attempts remain available in the catalog. The [community archive](community/) preserves the Lean files from the merged submissions alongside their original sources.

## Reproduction

Run `python3 scripts/verify.py` to check the catalog, source references, Git blob IDs and artifact hashes. Each featured directory gives its mathematical replay instructions and identifies what was checked. The [publication standard](CONTRIBUTING.md) explains how to add or correct a result.

The archive layout was inspired by [LuminaBench’s Solved Conjectures](https://github.com/LuminaBench/solved-conjectures). This repository is independently maintained. Upstream licenses and authorship are documented with the corresponding artifacts.
