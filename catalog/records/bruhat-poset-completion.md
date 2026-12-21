# The sharp cost of simultaneous Bruhat comparisons

Combinatorics · 2026-12-15 · Simultaneous insertion

**Question.** How many new largest letters can be necessary per word to realize a fixed partial order?

**Result.** At word length m ≥ 3, a longest chain of L ≥ 1 steps forces a worst case of exactly L(m − 2) + 1. For m = 2 the answer is the ceiling of L/2. An antichain or a one-letter alphabet costs zero.

**Verification.** Proof with Lean checks. Weak comparisons in strong Bruhat order are required on comparable vertices. The formalization gives the offset bound and alternating lower inequalities for m ≥ 3.

**Method and credit.** The paired insertion was motivated by Pan, Skandera and Wang. They proved the all-size comparison for their own bijection in Theorem 8.17. The simultaneous insertion question allows arbitrary words. There is no priority claim for the earlier conjecture. Sarvesh Kapre used OpenAI Codex to develop and test the arguments, write the solver and Lean proofs, and draft the paper.

**In this archive.** [Simultaneous Bruhat comparisons by inserting large letters](<../../solves/parity-bruhat/>)

## Sources

- [Pan, Skandera and Wang](<https://arxiv.org/abs/2606.13162>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9efb9390a9c4e3fb7f4005ff936bb5a7d17d3121/solves/parity-bruhat/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/73e547af3f2ff02111a1b23e968a9b1ea9e4a8a5/solves/parity-bruhat>)
- [Tableau criterion](<https://doi.org/10.37236/1246>)
- [Pan, Skandera and Wang, Theorem 8.17](<https://arxiv.org/abs/2610.04809v2>)
- [Separate formal treatment](<https://www.trureturing.org/research/psw-bruhat-increasing-bijection/>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268903>)
