# Sharp information amplification in two-query permutation channels

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/fe24ef5eb7e7d8dec16bdeb81d30d95142ba6918/solves/two-query-permutation-channels) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269415](https://doi.org/10.5281/zenodo.25269415) · [Download the proof ZIP](https://zenodo.org/records/25269415/files/two-query-permutation-channels-lean-v1.0.0.zip?download=1)

Read a permutation at a starting address. Use that answer to choose a permutation of addresses and read again. How much information can the separate two-read transcripts carry in total, compared with observing the full permutation once?

The worst relative entropy ratio grows as log n / log log n, with leading constant one. The cyclic rule attains that scale. Its chi-square ratio tends to (3 + √5)/2. Four Lean modules check the star packing, counting and scalar steps of the written proof.

Dinur, Keller and Marmor identified the adaptive composition. Czumaj, Kontogeorgiou and Paterson established the maximum-shift strategy and load asymptotic. The estimates concern information in these specific channels. The general cryptographic conjecture remains outside their scope.

[Dinur, Keller and Marmor](https://arxiv.org/abs/2505.00894v3) · [Carlen, Lieb and Loss](https://arxiv.org/abs/math/0508096) · [Czumaj, Kontogeorgiou and Paterson](https://doi.org/10.1002/rsa.21114) · [Anantharam and coauthors](https://arxiv.org/abs/1304.6133)

## Replay

Use Python 3.14 with assertions enabled. Only [the optional dense spectrum calculation](spectra.py) needs NumPy, tested with 2.3.5. Run in a fresh copy. The [small checks](check_bounds.py) exhaust the directed maps through seven vertices and check 532 nonempty size classes across 240 selector families. The pair identity tests use one integer input per size. The two enumeration passes each cover 409,110 permutations. Compare numeric results ignoring CSV line endings. The [earlier iterative estimates](spectral_probe_results.txt) are input for the [four corrections](results/corrections.csv). Use the [corrected table](results/spectral_probe_results.corrected.txt) for all 14 examples. Last digits can vary with the numerical library. The full entropy and projection arguments are in the manuscript.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PairFrame
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v PeelStar
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v StarCounting
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v StarPacking
python3 -IB check_bounds.py
python3 -IB verify_entropy_barrier.py --output rerun
python3 -IB closed_form_transcript.py --compare-csv rerun/exhaustive_checks.csv
python3 -IB closed_form_transcript.py --N 10007 --k 9 --compact
python3 -IB verify_maximum_load_advice.py --output rerun/advice.csv
python3 -IB spectra.py
```

## Authorship

Sarvesh Kapre used ChatGPT and OpenAI Codex to develop the arguments, prepare and check the programs and Lean proofs, and draft and revise the paper. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
