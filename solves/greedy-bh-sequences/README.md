# Lean proofs for the greedy Bₕ sequence

Sarvesh Kapre · Proof supplement v1.0.0 · December 2026

Start with zero and repeatedly append the least larger integer that keeps all sums of h elements unique up to permutation. Count positions from the first positive term. These 195 Lean modules prove three statements directly about that greedy construction.

| Entry file in `Proof/` | Theorem | Statement |
| --- | --- | --- |
| Degree.lean | `GreedyQuasipolynomial.greedy_terms_exact_degree` | For every fixed positive position k, the term is eventually polynomial in h on each residue class for a suitable modulus. Every polynomial has degree k−1. |
| Quartic.lean | `A369818.source_formula` | Six quartics give the fifth positive term, except for 153 at h = 4. |
| AllIndices.lean | `A369819.a369819_all_indices` | Thirty quintics give the sixth positive term from h = 11 onward. Ten initial values complete the formula. |

[Hexagon preprint 2612.01603v1](https://hexagonmath.org/2612.01603v1) · [Author PDF](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Replay log](replay.txt) · [Proofs at the archived revision](https://github.com/sarveshkapre/discoveries/tree/189168d8c7279443168eeb15065fe13a5910ab21/solves/greedy-bh-sequences)

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof supplement contains just the code, its license and replay instructions.

Archived software DOI [10.5281/zenodo.25145392](https://doi.org/10.5281/zenodo.25145392) · [Download the proof ZIP](https://zenodo.org/records/25145392/files/greedy-bh-proofs-v1.0.0.zip?download=1)

## Replay

Use Git, Python 3.9 or later and elan. Start in the folder containing `replay.py` and `lean-toolchain`. This setup fetches Lean, Mathlib and its module cache into the toolchain directory and a sibling checkout.

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
(cd ../mathlib4 && lake exe cache get)
python3 replay.py --mathlib ../mathlib4 --jobs 4
```

For an existing populated checkout, pass its path directly to `--mathlib`. Use `--jobs 2` to reduce memory use. The replay can run offline once Lean 4.33.1 and the pinned dependencies are installed. It builds the full local import graph in a fresh temporary directory, then checks that each theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`. No compiled proof artifacts are needed.

## Related work

[Kevin O’Bryant](https://arxiv.org/abs/2312.10910) gives growth bounds and the fifth-term conjecture. The [Agent 25 notes](https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md) and [Blake Stone’s argument](https://github.com/blakestone-x/math/blob/7de1c6ffbbc8d1cf8a83017e79f8fb349833bddb/Greedy-Bh/proof.tex) also give the fixed-position result. The notes cover the [fifth](https://github.com/FlareZ123/sniper/blob/661ae705d3f12f16412cd076842e8d1ca5869ec3/problems/greedy-bh-quasipolynomial/im-results/fifth-term-carry-agent25.md) and [sixth](https://github.com/FlareZ123/sniper/blob/9fe37f8e6b523baac28583e5f91ff33540559aab/problems/greedy-bh-quasipolynomial/im-results/sixth-term-carry-agent25.md) formulas. See also [Kapre’s fifth-term proof](https://github.com/lefttosolve2/open-math-agents/pull/109590) and [mjkang-estrella’s proof](https://github.com/lefttosolve2/open-math-agents/pull/232226). This release documents the Lean formalization and makes no claim of priority.

Sarvesh Kapre directed the research and followed the full mathematical argument. OpenAI Codex developed proof arguments, generated Lean sources and replay code, and drafted the text. The original Lean and Python sources are released under the MIT license in `LICENSE`. External dependencies retain their own licenses.
