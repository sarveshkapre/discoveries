# A binary family with a linear excess over half

Combinatorics · 2026-12-15 · Binary words

**Question.** Can the shortest most frequent subsequence beat half the word by a linear margin on a fixed binary alphabet?

**Result.** Yes. In m copies of the 87-letter block every maximizing subsequence has length greater than 2199m/50, or more than 50.55% of the input.

**Verification.** Proof and computation. Romman gave earlier counterexamples, including a binary one. The new argument controls arbitrary repetitions. The single-block count and padding proof are in the paper.

**No earlier match for this finding.** Ali Romman already disproved Conjecture 5.7 with a binary example. His growing family uses new letters in each block. The 87-letter construction keeps the alphabet binary for every repetition. [Literature review](<../../PRIORITY.md#fang-shortening>) · [Original question](<https://doi.org/10.56994/JXM.001.002.002>) · [Romman’s counterexamples](<https://doi.org/10.5281/zenodo.25175502>)

**Method and credit.** Ali Romman previously disproved the conjecture with a four-letter example, a growing-alphabet family and a 14-letter binary example. This study asks for a linear excess with a fixed binary alphabet. Bukh and Saatashvili study extremal frequencies. Sarvesh Kapre is the author. OpenAI Codex developed the repeated-block construction and assisted with the arguments, literature checks, code, formalization and writing.

**In this archive.** [A linear excess over half for the shortest most frequent binary subsequence](<../../solves/fang-subsequences/>)

## Sources

- [Fang’s Conjecture 5.7](<https://doi.org/10.56994/JXM.001.002.002>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/d5c8e501714e4c0b616c36394ad648d241760a0f/solves/fang-subsequences/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/e690bbe599a6c9619faa4dda5f70a77f6d8e3d67/solves/fang-subsequences>)
- [Ali Romman’s disproof and formalization](<https://github.com/aliromman/math/pull/42>)
- [Bukh and Saatashvili on frequencies](<https://arxiv.org/abs/2509.22619>)
- [Fang’s final statement, page 236](<https://jexpmath.org/index.php/jem/article/download/Vol-1Issue-2Paper-2/Vol-1Issue-2Paper-2/64885#page=21>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268664>)
