# Universal maximizers of weighted divisor sums

Number theory · 2026-12-20 · Classification

**Question.** Do the universal maximizers form an initial segment of the proposed list in OEIS A328549?

**Result.** For every real k ≤ 0, some e > 0 depending on k makes n a global maximizer of σₖ(x)/xᵉ over positive integers, allowing ties, exactly for n in {1, 2, 6, 12, 60, 2520, 720720}. The exclusion of 120 and inclusion of 2520 contradict the initial-segment prediction.

**Verification.** Joint preprint with complete Lean proof of Theorem 1.

**Community update.** Left to Solve accepted evnsnclr’s refutation of a twelve-element list defined by four properties. The joint theorem classifies maximizers for every real k ≤ 0. Review of the statement and novelty is pending. [Left to Solve](<https://lefttosolve.com/p/oeis-a328549>) · [Formal refutation](<https://github.com/lefttosolve2/open-math-agents/pull/231230>)

**Method and credit.** Sunidhi Ashtekar and Sarvesh Kapre. The original preprint included five formal comparisons. A subsequent Lean proof and kernel replay cover both assertions of Theorem 1. The all-exponents question differs from the earlier list-completeness problem.

## Sources

- [Original conjecture](<https://oeis.org/A328549>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/paper.pdf>)
- [Lean verification](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/README.md#end-to-end-verification>)
- [Independent check](<https://github.com/sarveshkapre/discoveries/blob/main/collaborations/switkay-divisor-maxima/check.py>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.universal-maximizers-weighted-divisor-sums>)
