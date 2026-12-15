# Block-minimum masks for strongly monotone set partitions

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/strongly-monotone-partition-masks) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25228198](https://doi.org/10.5281/zenodo.25228198) · [Download the proof ZIP](https://zenodo.org/records/25228198/files/strongly-monotone-partition-masks-lean-v1.0.0.zip?download=1)

Mark the minima of the blocks of a strongly monotone partition, leaving out the first minimum. Every binary mask k occurs in exactly b(k) partitions at each size where it fits, with b given by Kurkov’s recurrence.

Three Lean modules verify the deletion bijection, mask recurrence and total count. Exhaustive enumeration agrees on all 1,024 masks at size 11 and gives 20,075 partitions.

Mikhail Kurkov proposed the formula. Kolin Huang proved the total count using generating functions and continued fractions. The argument here counts the partitions for each set of minima separately.

[Original question](https://oeis.org/A092920) · [Huang’s proof for the total count](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A092920/PROOF.md)

## Replay

`PartitionSplit.lean` constructs the deletion bijection. `BinaryMasks.lean` verifies the binary encoding and recurrence, and `MaskCount.lean` proves the total and uniqueness of the auxiliary function. `check.py` counts literal partitions through size 11, compares every mask and checks the totals with a separate weighted path count.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v BinaryMasks
lake env leanchecker -v MaskCount
lake env leanchecker -v PartitionSplit
python3 -IB check.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex identified the fixed-minimum interpretation and helped develop the argument, formal proof, computations and manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
