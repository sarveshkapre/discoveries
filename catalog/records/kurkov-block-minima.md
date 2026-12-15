# Counting partitions with a specified set of block minima

Enumerative combinatorics · 2026-12-13 · Alternate proof

**Question.** Why does a sum over binary integers count strongly monotone partitions?

**Result.** The auxiliary value b(k) counts exactly the partitions with minimum mask k at every admissible size. Summing over k proves the proposed formula.

**Verification.** Lean checked. Kolin Huang’s earlier proof of the total uses a different method. The deletion proof gives a count for each mask.

**Method and credit.** Mikhail Kurkov proposed the formula. Kolin Huang proved the total count using generating functions and continued fractions. The argument here counts the partitions for each set of minima separately. Sarvesh Kapre directed the study. OpenAI Codex identified the fixed-minimum interpretation and helped develop the argument, formal proof, computations and manuscript.

**In this archive.** [Block-minimum masks for strongly monotone set partitions](<../../solves/strongly-monotone-partition-masks/>)

## Sources

- [Original question](<https://oeis.org/A092920>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9b1ad3b3a3abd824ba40c6241f3ea2b1b3aeefcc/solves/strongly-monotone-partition-masks/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/df64222aeef8b3ac95a1e6ee547f3582fc339426/solves/strongly-monotone-partition-masks>)
- [Huang’s proof for the total count](<https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A092920/PROOF.md>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25228198>)
