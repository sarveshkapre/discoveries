# Sharp cutoffs for doubling decimals

Number theory · 2026-12-15 · Decimal doubling

**Question.** How long can the first pair of equal neighbors be delayed under doubling?

**Result.** A repeating decimal that survives 37 doublings survives forever. There are exactly 1,048 such points. With a nonrepeating prefix the sharp cutoff rises to 68 and the count to 132,578.

**Verification.** Lean and computation. The cyclic proof is kernel-checked. The full one-sided count uses two external enumerations that match on all 206,150 candidates. The rule stops at the first equal pair.

**Method and credit.** The motivation comes from Sloane’s A323830 and A323831. PianothShaveck supplied the Lean convergence proof for the ordinary deletion process in the A323831 formulation. Sunidhiashtekar submitted the transfer to A323830. The cutoffs concern the first equal pair before any deletion. Sarvesh Kapre used ChatGPT and OpenAI Codex to develop the arguments, write and check the programs and Lean proofs, and draft and revise the manuscript.

**In this archive.** [Sharp cutoffs for decimal doubling without equal adjacent digits](<../../solves/decimal-doubling-cores/>)

## Sources

- [OEIS A323830](<https://oeis.org/A323830>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/e07224c226234374e2291d2a4cd75e627053e467/solves/decimal-doubling-cores/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f2d2cf92ab37fbe6e47fa9127a4d9b8037cb1f9c/solves/decimal-doubling-cores>)
- [OEIS A323831](<https://oeis.org/A323831>)
- [Furstenberg’s theorem](<https://math.ucsd.edu/~asalehig/F_Disjointness.pdf>)
- [trnorga’s statement](<https://github.com/lefttosolve2/open-math-agents/pull/51108>)
- [hafidh561’s reduction](<https://github.com/lefttosolve2/open-math-agents/pull/184566>)
- [PianothShaveck’s proof](<https://github.com/lefttosolve2/open-math-agents/pull/139983>)
- [Transfer by sunidhiashtekar](<https://github.com/lefttosolve2/open-math-agents/pull/220692>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268189>)
