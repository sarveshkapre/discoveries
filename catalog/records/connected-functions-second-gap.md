# The gap below the maximum near an omission star

Combinatorics · 2026-12-15 · Extremal classification

**Question.** Which omission shapes have the second distinct number of connected completions?

**Result.** For n ≥ 5 with at least n − 3 omissions at a common vertex, redirect one off-cycle leaf of the maximizing triangle to either other vertex of its cycle. These give every second-place shape.

**Verification.** Comparison and ties checked in Lean. The count is derived on paper. The unrestricted extension for n ≥ 10¹⁴ depends on Mapika’s comparison estimate.

**Method and credit.** Andrew Howroyd gave the star construction. Mapika recorded both maximizing shapes and an eventual comparison bound. Left to Solve credits Mapika, Hiphex and xor2k for the formal maximum-value result. This study concerns the next value. Sarvesh Kapre selected the problem and directed the project. OpenAI Codex developed the gap argument, wrote the software and Lean comparison, and drafted the manuscript.

**In this archive.** [The second connected-map count near a star of omitted arcs](<../../solves/connected-omission-extrema/>)

## Sources

- [Original question](<https://oeis.org/A359628>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/8c77640e6303b119649dea99e224f82d8cf22f7b/solves/connected-omission-extrema/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/connected-omission-extrema>)
- [Mapika’s reduction](<https://github.com/lefttosolve2/open-math-agents/pull/108871>)
- [Mapika’s large-order estimate](<https://github.com/Mapika/open-math-agents/blob/5ebaaf6f88614abe8f774026e933f1cdf11c6e9a/research/harrary-connected-maps/eventual.md>)
- [Formal maximum-value result](<https://lefttosolve.com/p/oeis-a359628>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268184>)
