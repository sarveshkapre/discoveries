# A prime orbit forces too many colors

Graph theory · 2026-12-15 · Symmetry

**Question.** Could two layers of 13 points carry a balanced five-coloring invariant under simultaneous translation?

**Result.** No. On one layer all six distance classes must have different colors. More generally a prime orbit of size p is impossible when 2r + 1 < p < (r + 1)².

**Verification.** Proof and computation. The 13-point obstruction was known. The Lean proof uses signed differences in a prime field. All 15 original pair witnesses replay.

**Method and credit.** The local framework comes from Robert Sneiderman’s overfull core argument. The fractional method adapts the cutoff work of Sneiderman and the contributors credited there. OutBlade gives an earlier exclusion at 13. Sneiderman and Xia–Szeider treat the full five-color case. Sarvesh Kapre is the author. OpenAI Codex assisted with the arguments, formalization, verification code, literature checks and writing.

**In this archive.** [A quadratic local bound for balanced edge colorings](<../../solves/balanced-coloring-rows/>)

## Sources

- [Erdős problem 617](<https://www.erdosproblems.com/617>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/81d2261520cb0c0997060f8a5613c771e1f9a144/solves/balanced-coloring-rows/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/60ac34b7aecb7a698887ff73f542d5009c177572/solves/balanced-coloring-rows>)
- [Sneiderman’s local core bound](<https://github.com/Robby955/erdos-617-fixed-cases/blob/3fcf23c7aa153bf98870dcd5fea2cf9efa7038fd/cutoff/proof/overfull-core.md>)
- [Fractional method and attribution](<https://github.com/Robby955/erdos-617-fixed-cases/blob/ae193aeb7acba177219a70394197460b6ce2701d/cutoff-9825/Argument.md>)
- [Brouwer’s Theorem 2](<https://ir.cwi.nl/pub/6791/6791D.pdf>)
- [Earlier finite symmetric cases](<https://github.com/OutBlade/erdos-notes/blob/main/notes/617-prime-symmetries.md>)
- [Xia and Szeider](<https://arxiv.org/abs/2610.24484>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25267826>)
