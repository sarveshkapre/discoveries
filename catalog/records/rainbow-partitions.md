# The exact anti-Ramsey number for set partitions

Extremal combinatorics · 2026-12-26 · Research result

**Question.** How many colours can we use on the nonempty proper subsets of a set if every partition into two or more parts must repeat a colour?

**Result.** The proposed bound is sharp from order five. The new range starts at eight, where the proof also classifies the extremal colourings.

**Verification.** Written proof and exact computations with the collision bound and two exceptional cases checked in Lean. Author preprint. A proposed complete solution of Janjić, Kamčev and Tukara, Question 6.1, and classification for r at least eight. Orders through seven are earlier results. The two Lean modules verify the representative charge from the stated rules and the small arithmetic checks at nine and eleven. The rest is a conventional proof, with reproducible exact integer and rational checks. No claim of first priority or peer review.

**No earlier match for this finding.** Janjić, Kamčev and Tukara gave the construction and asked for equality from r = 5. ElonSG and Su treat seven. Su’s check at eight covers one auxiliary inequality. The argument here gives the maximum for 8–127 by finite checks and for r ≥ 128 analytically. [Literature review](<../../PRIORITY.md#rainbow-partitions>) · [Original question](<https://arxiv.org/abs/2612.30376v1>) · [Seven-point argument](<https://github.com/the-omega-institute/trureturing/issues/46317>) · [Su · exact search](<https://doi.org/10.5281/zenodo.25565920>) · [Su · Proposition 4](<https://aixiv.online/pdf/2612.09094v1#page=4>)

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [The exact anti-Ramsey number for set partitions](<../../solves/rainbow-partitions/>)

## Sources

- [Janjić, Kamčev and Tukara, Question 6.1](<https://arxiv.org/abs/2612.30376v1>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/rainbow-partitions/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/rainbow-partitions>)
- [Paper and references](<https://sarveshkapre.com/papers/rainbow-partitions/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.exact-anti-ramsey-set-partitions>)
