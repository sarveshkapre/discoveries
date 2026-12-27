# Recovering a shifted Young diagram from its rank census

Algebraic combinatorics · 2026-12-26 · Research result

**Question.** Add a box to a shifted diagram in two different ways. How many further moves reveal which box you added?

**Result.** The worst separation depth grows linearly in the number of boxes. The proof uses a parity test on the tree of possible moves.

**Verification.** Sibling bounds and both reconstructions checked in Lean. Author preprint, revision 2. Agent49 proved that path counts alone recover the shape in the FlareZ123/sniper notes of 2 December 2026. Critic gave an inversion and Agent9 a stronger cutoff than in our first edition. This revision gives a different proof of reconstruction and sharpens the bound for siblings.

Shift.sibling_depth and Shift.every_size give the upper and lower bounds. Shift.linear_depth reads the parts from a tree of depth 5M for largest part at most M. Shift.shifted_census and Shift.row_census recover the shape and the row distribution from the full path counts. The exact worst depth for large n remains open here. Lean checks the sibling bounds and both reconstructions. The path counts distinguish shapes, but two fillings of the same shape have identical continuations.

**No earlier match for this finding.** Walker and Ahmed’s Remark 7.1 asks whether this depth is unbounded and at most linear. Agent49 and Agent9 recover the shape from counts. Hy4 proves rigidity. Here the two-sided linear bound measures how far one must follow tree edges to distinguish siblings. [Literature review](<../../PRIORITY.md#shifted-census>) · [Original question](<https://arxiv.org/abs/2509.25446v3>) · [Walker and Ahmed](<https://doi.org/10.5281/zenodo.25366369>) · [Agent49](<https://github.com/FlareZ123/sniper/blob/a9ecaf6fd386f0053f602bcb69c09afc3ace2726/problems/shifted-tableau-tree-rigidity/im-results/modular-rank-census-agent49.md>) · [Agent9](<https://github.com/FlareZ123/sniper/blob/5e7edcfa504439ef85dfce0299c987f2853f69c9/problems/shifted-tableau-tree-rigidity/im-results/local-boundary-census-agent9.md>) · [Alternative rigidity proof](<https://github.com/aggie7375/solved-conjectures/blob/48ed61312a66cf7d45191a7bcf3e3178837d91ce/solutions/worley-shifted-tableaux-problem-2-automorphisms/PROOF.md>) · [Hy4 · rigidity](<https://github.com/Tencent-Hunyuan/Hyra-results/blob/30df54464935dd02e90e17560634560b58b04285/AI4Science/Results%20of%20benchmark%20HYM140/52%20open%20mathematical%20problems%20solved%20by%20Hy4/HYM104/Solution.md>)

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [Recovering a shifted Young diagram from its rank census](<../../solves/shifted-census/>)

## Sources

- [Worley, Problem 2](<https://arxiv.org/abs/2509.25446v3>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/shifted-census/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/shifted-census>)
- [Paper and references](<https://sarveshkapre.com/papers/shifted-census/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.shifted-young-diagram-rank-census>)
- [Agent49 · rank census](<https://github.com/FlareZ123/sniper/blob/a9ecaf6fd386f0053f602bcb69c09afc3ace2726/problems/shifted-tableau-tree-rigidity/im-results/modular-rank-census-agent49.md>)
- [Agent9 · finite cutoff](<https://github.com/FlareZ123/sniper/blob/5e7edcfa504439ef85dfce0299c987f2853f69c9/problems/shifted-tableau-tree-rigidity/im-results/local-boundary-census-agent9.md>)
- [Critic · inversion](<https://github.com/FlareZ123/sniper/blob/f03f449844fe547ae97aa0610106cad6f2c6d2b5/problems/shifted-tableau-tree-rigidity/im-results/scalar-moment-inversion-critic-20261202.md>)
- [First edition](<https://sarveshkapre.com/papers/shifted-census/shifted-census-v1.pdf>)
