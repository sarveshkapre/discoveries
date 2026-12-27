# Ten-block stability on 58 points

Combinatorics · 2026-12-15 · Local exclusion

**Question.** Can we replace at most ten blocks of Boisclair’s family and keep at least 99 blocks?

**Result.** No different packing retains 89 or more of its 99 blocks at that size or larger. The other blocks can break all 72 symmetries.

**Verification.** Exhaustive through ten removals. Two enumeration methods agree in all 30 shared rows. Lean verifies the reduction to a maximum-conflict block, given the fresh family and available deletions. The earlier agent report covers up to five.

**No earlier match for this finding.** Boisclair supplied the packing. Qingzhumengxiao-math excluded exchanges removing up to five. The two searches extend that exclusion to ten without assuming symmetry of the replacement. The global maximum remains outside this result. [Literature review](<../../PRIORITY.md#packing-six-exchanges>) · [Original question](<https://mathoverflow.net/questions/349545>) · [Brouwer’s table](<https://aeb.win.tue.nl/codes/Andw.html>) · [Five-block exclusion](<https://isitsolved.com/journal/2612.00727/excluding-exchanges-of-at-most-five-blocks-in-a-fixed>) · [Reproduction files](<https://github.com/sarveshkapre/discoveries/tree/a6f5c10ee4bfdd509cd6511633d6393ad6b356d1/solves/six-set-packings>)

**Method and credit.** Elaqqad asked the question. Jordan Boisclair constructed both examples used here, listed under Bo by Andries Brouwer. The earlier report by qingzhumengxiao-math treated up to five removals. Vedran Krčadinac supplied the catalogue of 45-point designs. Sarvesh Kapre directed the project. OpenAI Codex developed arguments, wrote Lean and search code, ran checks and drafted the preprint.

**In this archive.** [Ten-block stability of a six-set packing on 58 points](<../../solves/six-set-packings/>)

## Sources

- [Original question](<https://mathoverflow.net/questions/349545>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/9c444889b156e839a9b3268817d6e5149d61fff1/solves/six-set-packings/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/a6f5c10ee4bfdd509cd6511633d6393ad6b356d1/solves/six-set-packings>)
- [Boisclair’s examples in Brouwer’s table](<https://aeb.win.tue.nl/codes/Andw.html>)
- [Earlier five-block calculation](<https://isitsolved.com/journal/2612.00727/excluding-exchanges-of-at-most-five-blocks-in-a-fixed>)
- [Krčadinac’s Steiner designs](<https://web.math.pmf.unizg.hr/~krcko/results/steiner.html>)
- [Resolvable designs at order 45](<https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-07-Main-Reprint.pdf>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269263>)
