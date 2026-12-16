# A limit on children with several negative literals

Proof complexity · 2026-12-15 · Counting bound

**Question.** If the forty inputs are used 40+s times, how many collision children can contain several negative literals?

**Result.** At most ⌊3s/2⌋. The capacities of one through four negative literals are 6, 2, 1 and 1 critical assignments. Five or more have zero capacity.

**Verification.** Capacity arithmetic in Lean. The finite checker verifies the capacities. The proof of the covering requirement is on paper.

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
