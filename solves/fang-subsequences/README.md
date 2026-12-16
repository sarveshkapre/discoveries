# A linear excess over half for the shortest most frequent binary subsequence

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/e690bbe599a6c9619faa4dda5f70a77f6d8e3d67/solves/fang-subsequences) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268664](https://doi.org/10.5281/zenodo.25268664) · [Download the proof ZIP](https://zenodo.org/records/25268664/files/fang-subsequences-lean-v1.0.0.zip?download=1)

There is an explicit 87-letter binary block whose every positive power has all most frequent subsequences longer than 733/1450 of the input. Padding yields the same lower bound for the limit inferior of the largest shortest-mode fraction over binary words. A deletion inequality gives a necessary condition on runs over any alphabet.

The bound controls all occurrences across block boundaries, including ties and different cuts of one output. A finite run count and a second procedure agree on 107,970 outputs for the block. The paper gives a hand proof and makes no optimality claim.

Ali Romman previously disproved the conjecture with a four-letter example, a growing-alphabet family and a 14-letter binary example. This study asks for a linear excess with a fixed binary alphabet. Bukh and Saatashvili study extremal frequencies.

[Fang’s Conjecture 5.7](https://doi.org/10.56994/JXM.001.002.002) · [Ali Romman’s disproof and formalization](https://github.com/aliromman/math/pull/42) · [Bukh and Saatashvili on frequencies](https://arxiv.org/abs/2509.22619) · [Fang’s final statement, page 236](https://jexpmath.org/index.php/jem/article/download/Vol-1Issue-2Paper-2/Vol-1Issue-2Paper-2/64885#page=21)

## Replay

Use Python 3.9 or later with assertions enabled. [RepeatedBlocks](RepeatedBlocks.lean) derives the bound on arbitrary powers from the one-block hypotheses. [CoreWeights](CoreWeights.lean) checks numerical estimates. The paper proves the block count and padding argument. The two complete counts of one block are outside Lean. [RunDeletion](RunDeletion.lean) proves the deletion inequality for any alphabet with decidable equality. The historical sample of 298 inputs happened to pass the proposed shortening test, including 94 ties. The reconstruction completes an additional input past the original state limit. Romman’s example refutes that shortening test. For a deterministic replay use the saved sample. The historical generator has a CPU budget and emits a timing field, so run it in a separate directory if desired.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BinaryBoundaries
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CoreWeights
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LinearExcess
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RepeatedBlocks
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RunDeletion
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v WeightedWords
python3 -IB block.py > check.txt
cmp check.txt block.txt
python3 -IB originals/probe/rebuild.py > probe.txt
cmp probe.txt originals/probe/rebuild.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex developed the repeated-block construction and assisted with the arguments, literature checks, code, formalization and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
