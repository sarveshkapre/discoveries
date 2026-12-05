# Formal replication of the 37-cell shell counterexample

Discrete geometry · 2026-11-28 · Replication

**Question.** Does every hole of n cells on the truncated-square tiling need a shell of the conjectured size?

**Result.** At n=37, a 20-cell connected shell suffices while the conjecture predicts 22. Lean verifies that the entire infinite exterior is connected.

**Verification.** Separate Lean proof of the 37-cell witness and infinite-exterior connectivity. The exact minimum at 37 remains undetermined by the witness.

**Method and credit.** Kolin Huang gave the earlier rectangular construction, the same witness and a Lean proof. Sarvesh Kapre formalized the single 37-cell case separately.

**In this archive.** [A Lean replication of Huang’s 37-cell shell](<../../solves/truncated-square-shell/>)

## Sources

- [OEIS A394511](<https://oeis.org/A394511>)
- [Earlier disproof and rectangular family](<https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A394511/COUNTEREXAMPLE.md>)
- [Huang’s earlier Lean development](<https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/OeisA394511.lean>)
