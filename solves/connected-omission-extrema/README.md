# The second connected-map count near a star of omitted arcs

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/fd03fd4f158c8385f4acf09ffa57b96dbd5d848c/solves/connected-omission-extrema) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268184](https://doi.org/10.5281/zenodo.25268184) · [Download the proof ZIP](https://zenodo.org/records/25268184/files/connected-omission-extrema-lean-v1.0.0.zip?download=1)

Each vertex forbids itself and one more target. When at least n − 3 vertices forbid the same target, the paper gives the exact second connected-map count and all shapes attaining it. The same shapes come second without that restriction for 5 ≤ n ≤ 15 and, using Mapika’s estimate, for n ≥ 10¹⁴.

Lean verifies the comparison and tie cases from the counting formulas. An independent enumeration covers 654,286 shapes over orders 3 to 15. The unrestricted second value at orders 16 through 10¹⁴ − 1 is left open.

Andrew Howroyd gave the star construction. Mapika recorded both maximizing shapes and an eventual comparison bound. Left to Solve credits Mapika, Hiphex and xor2k for the formal maximum-value result. This study concerns the next value.

[Original question](https://oeis.org/A359628) · [Mapika’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/108871) · [Mapika’s large-order estimate](https://github.com/Mapika/open-math-agents/blob/5ebaaf6f88614abe8f774026e933f1cdf11c6e9a/research/harrary-connected-maps/eventual.md) · [Formal maximum-value result](https://lefttosolve.com/p/oeis-a359628)

## Replay

Use Python 3.10 or later and a C++17 compiler with the GNU or Clang bit-counting builtins. The first command below rebuilds the smaller orders. The second includes the expensive sweeps through order fifteen. Compare each output row with ranking.txt. The count includes each unlabeled omission shape once. The verifier reconciles all orbit totals with Burnside’s lemma and compares every labeled case through order five.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v SecondGap
python3 verify.py 10
python3 verify.py 15
```

## Authorship

Sarvesh Kapre selected the problem and directed the project. OpenAI Codex developed the gap argument, wrote the software and Lean comparison, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
