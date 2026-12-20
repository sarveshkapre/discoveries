# Universal maximizers of weighted divisor sums

Number theory · 2026-12-20 · Classification

**Question.** Do the universal maximizers form an initial segment of the proposed list in OEIS A328549?

**Result.** For every real k ≤ 0, some e > 0 depending on k makes n a global maximizer of σₖ(x)/xᵉ over positive integers, allowing ties, exactly for n in {1, 2, 6, 12, 60, 2520, 720720}. The exclusion of 120 and inclusion of 2520 contradict the initial-segment prediction.

**Verification.** Joint preprint with partial Lean verification.

**Method and credit.** Sunidhi Ashtekar and Sarvesh Kapre. AI-assisted written proof, five Lean comparisons and independent arithmetic checks. The all-exponents question differs from the earlier list-completeness problem.

## Sources

- [Original conjecture](<https://oeis.org/A328549>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/paper.pdf>)
- [Lean verification](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/README.md#verification-scope>)
- [Independent check](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/check.py>)
