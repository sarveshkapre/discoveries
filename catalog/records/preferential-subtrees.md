# Common subtrees of preferential attachment trees

Probability and combinatorics · 2026-12-26 · Research result

**Question.** Pick a tree before a second tree starts growing. Once you see both trees, how large a connected piece can you match?

**Result.** Fix any tree before the draw. With high probability the largest match loses a fixed power of n. For independent draws, one exponent describes both the typical size and all fixed positive moments after taking the corresponding root.

**Verification.** Degree attachment checked in Lean for a fixed host and two independent draws. Written proofs for the growth exponent and moment estimates.. Author preprint, revision 2. Blake Stone’s Theorem 1 of 24 December 2026 already gives a polynomial gap for two independent affine trees. This revision distinguishes the uniform bound against a prescribed tree and gives a variational formula for the growth exponent of the best match among k independent copies for every fixed k ≥ 2.

PA.polynomial_gap and PA.independent_gap are the Lean theorems in the finite recursive model. Section 9 explains the graph interpretation. Theorem 2 proves the almost sure exponent, a strict improvement over matching by birth rank, the moment bounds and the upper tails. The explicit saving for degree attachment is too small to predict finite sample sizes. Lean checks the fixed-tree and two-draw bounds for attachment proportional to degree. The graph interpretation, other growth rules, exponent and moment estimates have written proofs.

**No earlier match for this finding.** The earlier Lean disproof and Stone’s Theorem 1 bound matches between independent draws. A fixed host can be arbitrarily unlikely under that distribution. The extension controls even that choice, provided it precedes the draw. [Literature review](<../../PRIORITY.md#preferential-subtrees>) · [Original question](<https://arxiv.org/abs/2609.30098v1>) · [mattk7 and collaborators](<https://github.com/lefttosolve2/open-math-agents/pull/122274>) · [Stone · Theorem 1](<https://github.com/blakestone-x/math/blob/b91424a12f5e721da54ffe98572b98c8e8d6f031/Probability/Baumler-et-al-Affine-PA-Common-Subtree-Polynomial-Gap-20261224/paper.tex>) · [He · birth-rank abstract](<https://api.datacite.org/dois/10.5281/zenodo.25147733>)

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [Common subtrees of preferential attachment trees](<../../solves/preferential-subtrees/>)

## Sources

- [Bäumler et al., Section 1.3](<https://arxiv.org/abs/2609.30098v1>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/preferential-subtrees/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/preferential-subtrees>)
- [Paper and references](<https://sarveshkapre.com/papers/preferential-subtrees/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.common-subtrees-preferential-attachment>)
- [Blake Stone · Theorem 1](<https://github.com/blakestone-x/math/blob/b91424a12f5e721da54ffe98572b98c8e8d6f031/Probability/Baumler-et-al-Affine-PA-Common-Subtree-Polynomial-Gap-20261224/paper.tex>)
- [First edition](<https://sarveshkapre.com/papers/preferential-subtrees/preferential-subtrees-v1.pdf>)
