# Verifying Mathar’s recurrence for Kimberling’s interpolation sequence

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/f005afd84eb8b4e39447fd577030202c03e744bb/solves/mathar-interpolation) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25227637](https://doi.org/10.5281/zenodo.25227637) · [Download the proof ZIP](https://zenodo.org/records/25227637/files/mathar-interpolation-lean-v1.0.0.zip?download=1)

Kimberling’s interpolation sequence has consecutive ratio tending to 4. Mathar’s four-term recurrence holds starting at index 3. The Lean proof verifies both results and the signed Catalan formula directly from the interpolation data.

The three Lean theorems use the standard axioms. A separate barycentric calculation checks 151 terms in exact rational arithmetic and reproduces the 26 displayed OEIS terms.

Stephen Lamb gave the recurrence, the Catalan formula and the limit in October 2026. TruReTuring also reported a Lean candidate for the recurrence. agchua refuted the proposed ratio of one quarter. The contribution here is a separate formal verification of known results.

[Original question](https://oeis.org/A394578) · [Stephen Lamb’s paper](https://doi.org/10.5281/zenodo.23282934) · [Earlier Lean candidate](https://github.com/the-omega-institute/trureturing/issues/24071#issuecomment-6516414455) · [Earlier ratio refutation](https://github.com/lefttosolve2/open-math-agents/pull/19668) · [Credit & review](https://github.com/lefttosolve2/open-math-agents/issues/113263)

## Replay

The file `InterpolationRecurrence.lean` starts from the Lagrange interpolant at the specified nodes. The three declarations `mathar_recurrence`, `term_succ_eq` and `ratio_tendsto_four` were replayed without any external conjecture as an assumption. The checker reconstructs the terms without using the product identity. Its digest uses the decimal integers at indices 0 through 25 in [the OEIS entry](https://github.com/oeis/oeisdata/blob/cb8e17da1db254f290c44a12186e44dfb184986d/seq/A394/A394578.seq), joined by commas with no whitespace.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v InterpolationRecurrence
python3 -IB check.py
```

## Authorship

Sarvesh Kapre directed the verification. OpenAI Codex assisted with the derivation and wrote the formal proof, the rational checker and the exposition. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
