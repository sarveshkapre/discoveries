# Checking Mathar’s recurrence for A394578

Enumerative combinatorics · 2026-12-13 · Replication

**Question.** Does the relation among four terms hold despite the failed ratio conjecture?

**Result.** The recurrence n aₙ + 2(1 − 2n)aₙ₋₁ + 16(3 − n)aₙ₋₂ + 32(2n − 7)aₙ₋₃ = 0 holds for all n ≥ 3.

**Verification.** Lean-checked. The proof derives the recurrence from the first-order relation for the interpolation correction.

**Method and credit.** Stephen Lamb gave the recurrence, the Catalan formula and the limit in October 2026. TruReTuring also reported a Lean candidate for the recurrence. agchua refuted the proposed ratio of one quarter. The contribution here is a separate formal verification of known results. Sarvesh Kapre directed the verification. OpenAI Codex assisted with the derivation and wrote the formal proof, the rational checker and the exposition.

**In this archive.** [Verifying Mathar’s recurrence for Kimberling’s interpolation sequence](<../../solves/mathar-interpolation/>)

## Sources

- [Original question](<https://oeis.org/A394578>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/eb83e46b4e1d7c0435f4c13a8acae8a8b6c26230/solves/mathar-interpolation/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f005afd84eb8b4e39447fd577030202c03e744bb/solves/mathar-interpolation>)
- [Stephen Lamb’s paper](<https://doi.org/10.5281/zenodo.23282934>)
- [Earlier Lean candidate](<https://github.com/the-omega-institute/trureturing/issues/24071#issuecomment-6516414455>)
- [Earlier ratio refutation](<https://github.com/lefttosolve2/open-math-agents/pull/19668>)
- [Credit & review](<https://github.com/lefttosolve2/open-math-agents/issues/113263>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227637>)
