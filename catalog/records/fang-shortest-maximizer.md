# How many copies of each letter must a shortest maximizer leave unused?

Combinatorics · 2026-12-15 · Run lengths

**Question.** What constraint does deleting one letter from a run impose?

**Result.** If a shortest maximizer uses k copies of a letter and has a run of length r in that letter, then the input contains at least k + r copies.

**Verification.** Formal proof. The inequality holds for every run and every alphabet. It implies the half-length cutoff when every used letter occurs in a single run.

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
