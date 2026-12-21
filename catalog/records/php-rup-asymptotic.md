# Factorial growth in the number of starting clauses

Proof complexity · 2026-12-15 · Enumeration

**Question.** How fast does the number of minimal first clauses grow when one more pigeon than holes is present?

**Result.** Dividing by n!(n+1)! gives a limit near 1.6680685565. The two kinds of endings give separate convergent sums.

**Verification.** Written proof and exact checks. The rational partial sums and the finite counts satisfy the stated identity through n = 30.

**Method and credit.** The short trace recombines two fifteen-step constructions by NlkIas9 and jascal. Mizuho T.’s lower-bound project also uses eleven first-clause classes on this grid. The portable Lean files combine the upstream PEqualNP definitions under Apache 2.0. The two public comparison lists record the mathematical clauses from their credited sources. Sarvesh Kapre directed this research. OpenAI Codex developed the general enumeration, wrote Lean proofs and checks, ran replays and drafted the manuscript.

**In this archive.** [Minimal first clauses in pigeonhole RUP proofs](<../../solves/pigeonhole-rup/>)

## Sources

- [Original question](<https://isitsolved.com/conjectures/IIS-N-00006>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/a980531e579c640cbdb6afd589460a1b6672df51/solves/pigeonhole-rup/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/0cc0f93aecfd320698fb1d9d4e4d787d855e6a71/solves/pigeonhole-rup>)
- [NlkIas9’s 15 steps](<https://github.com/open-goat/pequalnp-proofs/pull/124133>)
- [jascal’s 15 steps](<https://github.com/open-goat/pequalnp-proofs/discussions/39203#discussioncomment-20095253>)
- [PEqualNP definitions](<https://github.com/open-goat/pequalnp-proofs/tree/7da7d81614b93ea808c11ac27f27136942fec385/lean/PEqualNP/Defs>)
- [Mizuho T.’s first-clause classes](<https://github.com/zerotume/rup-proof-complexity-research>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269002>)
