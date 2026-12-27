# Fluctuations of the largest common subtree of two uniform attachment trees

Probability and combinatorics · 2026-12-27 · Research result

**Question.** Let two trees grow independently, with each new vertex attaching to a uniformly chosen older vertex. Does the largest tree common to both settle down to a constant when we divide its size by its mean?

**Result.** No. Even with the roots fixed, the match can exceed any fixed multiple of the average free score with probability bounded away from zero on a sequence of sizes.

**Verification.** Lean checks nonconcentration, the growth exponent and the log moment formula for all real powers. The sharper tail estimates and the description of possible limit laws have written proofs. Bäumler and coauthors ask about a constant or a nontrivial limiting law. Theorem 1 rules out a constant for each score. Theorem 3 gives the cost of simultaneous deviations of the two exponents along all sizes. Theorems 4 and 5 describe tails and exact ties on sets of sizes of lower logarithmic density arbitrarily close to one.

Variation.typical_blocks uses the actual expected free score. Variation.mixed_moments includes negative powers. The two scores are measured on the same pair of trees. Convergence to a single limiting distribution remains open in this paper.

**No earlier match for this finding.** Bäumler and coauthors reported simulations and posed the limit question in §1.3. Growth exponents and He’s diameter and degree estimates leave relative fluctuations open. This proof rules out concentration and leaves convergence in distribution unsettled. [Literature review](<../../PRIORITY.md#tree-fluctuations>) · [Original question](<https://arxiv.org/pdf/2609.30098v1#page=7>) · [Earlier growth bounds](<https://github.com/sarveshkapre/discoveries/blob/2890b3dabd6bc7d6f24c80d546bf1a83576ad06a/solves/ranked-branches/paper.pdf>) · [He · structural abstract](<https://api.datacite.org/dois/10.5281/zenodo.25126165>) · [Lean](<https://github.com/sarveshkapre/discoveries/blob/0d3b7672684014e72402d18f3ca0120ea5bb51f7/solves/tree-fluctuations/Variation.lean>)

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex selected the question, developed the arguments, wrote the proofs and checks, and drafted the manuscript.

**In this archive.** [Fluctuations of the largest common subtree of two uniform attachment trees](<../../solves/tree-fluctuations/>)

## Sources

- [Bäumler et al. · page 7](<https://arxiv.org/pdf/2609.30098v1#page=7>)
- [Paper and proof files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/tree-fluctuations/>)
- [Paper and references](<https://sarveshkapre.com/papers/tree-fluctuations/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.uniform-attachment-tree-fluctuations>)
- [Previous upper bound · Lean](<https://github.com/lefttosolve2/open-math-agents/pull/122274>)
- [Earlier exponent and branch matching](<https://github.com/sarveshkapre/discoveries/blob/2890b3dabd6bc7d6f24c80d546bf1a83576ad06a/solves/ranked-branches/paper.pdf>)
- [Growth for preferential attachment](<https://github.com/sarveshkapre/discoveries/blob/b8a35576aae711eeadaadbfb7d2c2df723cb4ebf/solves/preferential-subtrees/paper.pdf>)
