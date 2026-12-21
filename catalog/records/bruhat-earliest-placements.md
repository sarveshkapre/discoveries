# Earliest placements with a matching lower bound

Combinatorics · 2026-12-15 · Insertion schedules

**Question.** Can we find the exact minimum for an individual assignment of permutations?

**Result.** One prefix sweep per edge and a longest-path computation give the earliest positions. A path of prefix-rank obstructions certifies the answer. Using the same order for the new letters everywhere suffices.

**Verification.** Written proof and checks. The solver uses only the generating comparisons of an acyclic graph. For a fixed common order the schedules form a distributive lattice in the positions of the old letters.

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
