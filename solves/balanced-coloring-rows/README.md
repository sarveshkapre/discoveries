# A quadratic local bound for balanced edge colorings

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/60ac34b7aecb7a698887ff73f542d5009c177572/solves/balanced-coloring-rows) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25267826](https://doi.org/10.5281/zenodo.25267826) · [Download the proof ZIP](https://zenodo.org/records/25267826/files/balanced-coloring-rows-lean-v1.0.0.zip?download=1)

In a balanced r-coloring every r + 1 vertices see all r colors. Fix one color. If s ≥ 5 and r ≥ 7s(s − 3) + 2, then every sr + 1 vertices contain s + 1 vertices avoiding it. A separate count allows r ≥ 56 at s = 5. The size sr + 1 is sharp for prime powers r in this range.

The sufficient threshold is quadratic in s. The local argument uses a minimum partition and independently enlarges its rows. A separate theorem excludes translation-invariant balanced colorings on a prime layer of size 2r + 1 < p < (r + 1)². The main theorem gives no new global cutoff for Erdős 617.

The local framework comes from Robert Sneiderman’s overfull core argument. The fractional method adapts the cutoff work of Sneiderman and the contributors credited there. OutBlade gives an earlier exclusion at 13. Sneiderman and Xia–Szeider treat the full five-color case.

[Erdős problem 617](https://www.erdosproblems.com/617) · [Sneiderman’s local core bound](https://github.com/Robby955/erdos-617-fixed-cases/blob/3fcf23c7aa153bf98870dcd5fea2cf9efa7038fd/cutoff/proof/overfull-core.md) · [Fractional method and attribution](https://github.com/Robby955/erdos-617-fixed-cases/blob/ae193aeb7acba177219a70394197460b6ce2701d/cutoff-9825/Argument.md) · [Brouwer’s Theorem 2](https://ir.cwi.nl/pub/6791/6791D.pdf) · [Earlier finite symmetric cases](https://github.com/OutBlade/erdos-notes/blob/main/notes/617-prime-symmetries.md) · [Xia and Szeider](https://arxiv.org/abs/2610.24484)

## Replay

Use Python 3.9 or later with assertions enabled and Clang or GCC in C++17 mode. Nine Lean modules verify the row inequalities, list argument and contradiction from the hypotheses of [LocalContradiction](LocalContradiction.lean). The extraction from the graph, stability theorem and five-row argument are written proofs. [ShortRatio](ShortRatio.lean) and [CyclicLayer](CyclicLayer.lean) prove the prime obstruction for a color function on signed differences. The historical arithmetic scripts check the earlier quartic calculation by two methods. The finite programs check the 15 witnesses on 13 vertices, 425 prime parameters up to 18 colors, the 200 equivalent choices for the extra color-zero edge and the specified affine repair family. No claim about all possible affine recolorings is needed. Run from this directory.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v BlockingPair
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CostMatrix
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CyclicLayer
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v FractionalPrice
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ListProduct
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LocalContradiction
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v LocalEnvelope
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairPayments
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PriceLimit
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v RowSelection
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v ShortRatio
python3 -IB originals/arithmetic/audit_quartic_bases.py > table.json
cmp table.json originals/arithmetic/dp.json
python3 -IB originals/arithmetic/verify_quartic.py > check.txt
cmp check.txt originals/arithmetic/check.txt
python3 -IB originals/affine/layer.py > layer.txt
cmp layer.txt originals/affine/layer.txt
c++ -std=c++17 -O3 originals/affine/rescue.cpp -o rescue
./rescue > rescue.txt 2>&1
cmp rescue.txt originals/affine/rescue.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the arguments, formalization, verification code, literature checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
