# The 56-point transversal case

Combinatorics · 2026-12-15 · Conditional construction

**Question.** Which nontrivial group partition can support a transversal six-set design covering every cross pair on 56 points?

**Result.** It requires one group of eleven, 45 singletons and 99 blocks. Deleting the eleven labels leaves a resolvable Steiner design on 45 points. Two blocks inside the large group give 101 blocks while retaining the 99.

**Verification.** Group type, resolution and filling verified in Lean. The converse in the paper attaches a new point to each parallel class. No design is claimed.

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
