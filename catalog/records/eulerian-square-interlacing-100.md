# Strict interlacing of the squared Eulerian triangle through row 1,024

Combinatorics · 2026-12-15 · Interlacing

**Question.** Do the nonzero roots of consecutive rows alternate strictly?

**Result.** Yes, through 1,024. An independent integer verifier checks both polynomials at both ends of all 522,753 separating intervals.

**Verification.** Proof and computation. The programs establish a finite range. Lean verifies the sign-bracket implication and rounding estimates.

**Method and credit.** Mao and Wang posed the real-rootedness question. Qihang Xie reported interlacing through 300 in the December revision and proposed an all-orders proof of real-rootedness. Chengyi Fang separately treated products of weighted Delannoy triangles. Sarvesh Kapre is the author. OpenAI Codex assisted with the mathematical arguments, literature comparison, implementation, verification, formalization and writing.

**In this archive.** [Strict interlacing through row 1024 of the squared Eulerian triangle](<../../solves/eulerian-matrix-square/>)

## Sources

- [The Narayana transformation](<https://arxiv.org/abs/2607.01572v1>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/57226567cddf3b358a7c31e879552032ecee14c3/solves/eulerian-matrix-square/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/f250ae6ac694154a260a138145d77f64c2fc1399/solves/eulerian-matrix-square>)
- [Xie’s November version](<https://doi.org/10.5281/zenodo.24630779>)
- [Xie’s December revision, Lemma 8.1](<https://aixiv.online/pdf/2612.03519v2#page=17>)
- [Fang’s separate Delannoy result](<https://hexagonmath.org/2611.01343v1>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268662>)
