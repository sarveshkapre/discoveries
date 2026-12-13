# Exact deletion minima for a unique cycle on six-row grids

Graph theory · 2026-12-13 · Research result

**Question.** How few vertices can one remove from a six-row grid so that the induced graph has exactly one undirected Hamiltonian cycle?

**Result.** Remove as few vertices as possible from a six-row grid so that exactly one cycle visits every remaining vertex. For n ≥ 16 columns the minimum is 2⌊n/5⌋ + 2. A finite certificate also gives all fourteen earlier values starting at n = 2. The minima for n = 2 through 15 are 0, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6.

**Verification.** Lean-checked. Lean checks the lower bound and a matching construction for every length from two onward. A separate program reconstructed all 32,256 transitions. Cycles are counted as undirected edge sets.

**Method and credit.** Maxime Jaccon posed the problem. Rob Pratt and Tomas Sirgedas supplied finite results. A collective project reported a linear lower bound for a wider class of widths. This study determines the exact minimum at width six. Sarvesh Kapre directed this study. OpenAI Codex assisted with the mathematics, wrote the formal proofs and code, and drafted the manuscript.

**In this archive.** [Exact deletion minima for unique Hamiltonian cycles on six-row grids](<../../solves/six-row-grid-minima/>)

## Sources

- [Original question](<https://math.stackexchange.com/questions/5109188/minimum-number-of-forbidden-cells-for-a-unique-loop-on-m-times-n-grid>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/six-row-grid-minima/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/six-row-grid-minima>)
- [Finite data from Tomas Sirgedas](<https://gist.github.com/TomasSirgedas/e3b991bc50bde1d7bb4538c549d2782c>)
- [Earlier width classification](<https://collective-evidence-79c148.workspace-350227.chatgpt.site/grid-classification/grid_width_classification.html>)
