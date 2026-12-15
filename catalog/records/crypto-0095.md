# Absolute overlap and typical symmetric perceptron fibers

Probability theory · 2026-12-15 · Proposed bound

**Question.** How many inputs share a typical output of the symmetric binary perceptron under the absolute-overlap condition of Benedetti et al.?

**Result.** At density 0.9 and width 0.675, the note proposes a typical fiber size of about 2^(0.1n), with most inputs having small absolute overlap with the sampled input.

**Verification.** Under review. The submission proposes c/0113 as a revision to c/0095. Lean covers six finite steps. The probabilistic argument awaits review and the computational question stays open.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex developed the submitted arguments and checks.

## Sources

- [Original question](<https://aicr.info/c/0095/>)
- [GitHub PR #335](<https://github.com/crypto-conjura/crypto-conjura.github.io/pull/335>)
- [Research note](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/pdf/proof.pdf>)
- [Proposed statement](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/pdf/main.pdf>)
- [Checks](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/check.py>)
- [Source · main](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/latex/main.tex>)
- [Source · proof](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/latex/proof.tex>)
- [Lean · Overlap.lean](<https://github.com/sarveshkapre/crypto-conjura.github.io/blob/168d2b6b33a36ee9769b5ae55271be0fb51de481/c/0113/lean/Overlap.lean>)
- [Benedetti et al., Definition 3.1](<https://arxiv.org/html/2606.03807v1#S3>)
