# A 1/38 bound for Recamán’s sequence

Combinatorics · 2026-12-15 · Growth bound

**Question.** How fast can Recamán’s sequence grow when each legal subtraction is compulsory?

**Result.** For every N ≥ 0, the terms of Recamán’s sequence satisfy 38a(N) ≤ N² + 464N(⌊√N⌋ + 3). Hence limsup a(N)/N² ≤ 1/38. The argument uses both directions of the rule in Chardine’s game. Subquadratic growth and the general witness conjecture remain open here.

**Verification.** Lean and compiled search. Partial bound. The finite check uses native_decide and retains the compiler assumption on replay. No claim of priority or peer review.

**No earlier match for this finding.** The earlier 1/22 estimate used arbitrary walks. The sharper bound uses the rule for descents as well as rises in Chardine’s game. Ma and Zhang distinguish both results and attribute 1/38 to Kapre on page 3. [Literature review](<../../PRIORITY.md#recaman-game-growth>) · [Original question](<https://arxiv.org/abs/2612.03291>) · [Earlier estimate](<https://sarveshkapre.com/papers/witnessed-rise-bound/>) · [Ma and Zhang](<https://doi.org/10.5281/zenodo.25464750>) · [Finite verification](<https://github.com/sarveshkapre/discoveries/tree/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen>)

**Method and credit.** Clément Chardine introduced the game and window argument. The earlier 1/22 estimate used arbitrary unit walks. The new argument rules out witnessed descents at high levels and tests whether several rises can share a consistent past. OpenAI Codex developed the argument, programs and Lean proofs, and drafted the manuscript. Sarvesh Kapre reviewed the argument.

**In this archive.** [A 1/38 growth bound for Recamán’s sequence](<../../solves/recaman-nineteen/>)

## Sources

- [Original question](<https://arxiv.org/abs/2612.03291>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen>)
- [Axiom report](<https://github.com/sarveshkapre/discoveries/blob/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen/axioms.txt>)
- [Independent check](<https://github.com/sarveshkapre/discoveries/blob/f31b60a14f58f76b7a84217545c4e04e9d5705fa/solves/recaman-nineteen/direct.py>)
- [Earlier 1/22 bound](<https://sarveshkapre.com/papers/witnessed-rise-bound/>)
- [Chardine’s game notes](<https://github.com/eyusd/recaman-growth/blob/main/OPEN.md>)
- [AFTD on arbitrary walks](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-13-op-2872/>)
