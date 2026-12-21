# Thirteen learned clauses and one empty clause

Proof complexity · 2026-12-15 · Upper bound

**Question.** How short a reverse unit propagation trace can be exhibited for five pigeons and four holes?

**Result.** A trace of thirteen nonempty clauses reaches the empty clause on step fourteen from the 45 inputs.

**Verification.** Witness verified in Lean. This gives 14 steps under PEqualNP counting and 13 under IIS-N-00006 counting. It does not decide the twelve-clause target under either convention.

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
