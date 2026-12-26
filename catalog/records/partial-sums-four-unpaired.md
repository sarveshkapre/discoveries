# At most four missing negatives

Combinatorics · 2026-12-15 · Distinct partial sums

**Question.** Can one remove the density restriction from the four-unpaired case?

**Result.** Yes. Reduce to a set of total zero without increasing either size or unpaired count. Lin’s constructions then cover every set with at most four unpaired elements.

**Verification.** Partial result. Only nonempty prefixes must be distinct. This leaves the unrestricted problem open here.

**Method and credit.** The paper uses Zexin Lin’s inverse-pair and three-hole constructions and adapts his height argument to the nonempty-prefix problem. Peiru Kuang and Yan Wang cover sufficiently large sets. The estimate here depends explicitly on the number of opposite pairs. Sarvesh Kapre is the author. OpenAI ChatGPT assisted the initial study and computation. OpenAI Codex developed the projected bound and periodic extension, wrote the Lean proofs, checked the computation and drafted the paper.

**In this archive.** [Opposite pairs and distinct partial sums in a prime field](<../../solves/prime-field-orderings/>)

## Sources

- [Erdős problem 475](<https://www.erdosproblems.com/475>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/4f0fdaeaa3a16625184a9f5cc5a76be31fae6603/solves/prime-field-orderings/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/69443d52964e5c9a688dae9f628287b606f43c2b/solves/prime-field-orderings>)
- [Lin on inverse pairs](<https://github.com/oscar030406/math-conjecture-blitz/blob/acd18fd8338d0d486c06b76bf417a5734298b9d5/alspach-strong-sequenceability/docs/inverse-pairs.md>)
- [Lin on unpaired elements](<https://github.com/oscar030406/math-conjecture-blitz/blob/acd18fd8338d0d486c06b76bf417a5734298b9d5/alspach-strong-sequenceability/docs/three-unpaired.md>)
- [Lin, Section 9](<https://aixiv.online/abs/2611.03107>)
- [Kuang and Wang](<https://arxiv.org/abs/2612.02209>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649749>)
