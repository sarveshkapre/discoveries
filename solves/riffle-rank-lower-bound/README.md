# Two-block riffle rank on 32 symbols

Sarvesh Kapre proves that exact equality on 32 symbols requires at least 93 terms in the two-block riffle model over every field. Whether 93 suffice is open. The [paper](paper.pdf) and its [TeX source](paper.tex) present the argument first posted in the [November 2026 archive](https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound).

Archived software DOI [10.5281/zenodo.25657396](https://doi.org/10.5281/zenodo.25657396) · [Download the proof ZIP](https://zenodo.org/records/25657396/files/riffle-rank-lower-bound.zip?download=1)

## Reproduce the result

From this directory, run the exact integer checks with Python 3 and its standard library.

    python3 -I upstream/check_90.py
    python3 -I upstream/check_89.py
    python3 -I upstream/check_binary_four.py

The first command checks the four block inequalities in the proof of 93. The maximum admissible sums are 55, 57, 59 and 61, each below the required 64. It also constructs six exact decoders for a separate rational example and checks its 41,664 triples. The other commands reproduce the earlier rational quotient counts and four-symbol binary calculation.

With Lean's elan toolchain manager and a C toolchain available, use the pinned Lake project for the formal components.

    lake exe cache get
    lake build RiffleProofs

The source edition was also replayed with Lean's external kernel checker for the shared definition and all six proof modules. The original macOS replay driver and instructions are preserved in the upstream archive. [Replay output](upstream/block-lean-replay.txt)

## Proof and credit

The [rectangular proof](upstream/DYADIC.md) and its Lean modules establish the dimension and shortening bounds. [SchurBlockCaps.lean](upstream/SchurBlockCaps.lean) verifies the decoder-product identity, the finite bounds on each block and their summation. The [written reduction](upstream/BLOCKS.md) derives the block structure for arbitrary overlapping decoders using [Theorem 3.3 of Mirandola and Zémor](https://arxiv.org/abs/1501.06419). The 93-term theorem has a written proof with formally checked components.

Benjamin Rossman introduced riffle rank. The [PEqualNP definition](upstream/PEqualNP/Defs/RiffleRank.lean) and the 22 original research files are included under the upstream [Apache 2.0 license](LICENSE). The [source manifest](source.json) identifies the original revision and file hashes. The [upstream discussion](https://github.com/open-goat/pequalnp-proofs/discussions/26249) credits tomatotomata's work on recovery-code upper bounds.
