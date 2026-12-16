# A quarter of the collision rules in the large-grid limit

Proof complexity · 2026-12-15 · Asymptotic lower bound

**Question.** How many different collision inputs must a non-tautological resolution refutation use at least twice?

**Result.** For n+1 pigeons and n holes, the fraction is at least 1/4 − O(1/n). The covering condition alone has an asymptotically matching construction.

**Verification.** Written proof with Lean lemmas. The construction is a cover. It need not come from a legal proof. Counting multiplicities is different from bounding total length.

**Method and credit.** The graph estimate uses the Moon–Moser inequality. Haken proved exponential total size lower bounds. For five pigeons, flixen5 supplied the earlier 110-line lower bound and Solareyon supplied the 156-line control. Sarvesh Kapre directed this study. OpenAI Codex developed the proofs, wrote the Lean and Python files, ran checks and drafted the preprint.

**In this archive.** [How many collision axioms must resolution reuse?](<../../solves/pigeonhole-resolution/>)

## Sources

- [Original question](<https://github.com/open-goat/pequalnp-proofs/pull/22485>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/a980531e579c640cbdb6afd589460a1b6672df51/solves/pigeonhole-resolution/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/0cc0f93aecfd320698fb1d9d4e4d787d855e6a71/solves/pigeonhole-resolution>)
- [Haken on total proof size](<https://doi.org/10.1016/0304-3975(85)90144-6>)
- [Moon–Moser inequality, Theorem 4](<https://www.math.toronto.edu/swastik/courses/rutgers/graphtheory-F11/hom-inequalities.pdf>)
- [Solareyon’s 156-line certificate](<https://gist.github.com/Solareyon/ce9f7f4e0c270c5b0e0fa3613bf4f46e/60400caed34b56d281cf841007ca05ae0e44c9be>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268907>)
