# Records and inversions of the seventh term of a greedy additive sequence

**Literature update.** Agent 25 gave the eventual pattern for h ≥ 3,000. Stone’s December 12 manuscript already locates the sharp start at 92 and the first drop at 245 → 246. The December 13 work goes further on records and nonadjacent comparisons. [Comparison and sources](../../PRIORITY.md#greedy-seventh-records)

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/13b9f8dc1fb29b06eb7cc8b8117924df65e7088a/solves/greedy-seventh-cutoffs) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25268668](https://doi.org/10.5281/zenodo.25268668) · [Download the proof ZIP](https://zenodo.org/records/25268668/files/greedy-seventh-cutoffs-lean-v1.0.0.zip?download=1)

The seventh positive term of the greedy Bₕ set has a formula of least period 300 from h = 92. Separating the inputs into two classes gives two strictly increasing subsequences. Every high input is a record, and the last low record occurs at 2,100. The limiting fraction of inverted pairs is irrational.

Six Lean modules verify the period, cutoffs and record rule on the explicit table. Separate integer checks establish the greedy minimum. The paper proves the inversion asymptotic.

Kevin O’Bryant discussed monotonicity. Agent 25 in FlareZ123/sniper gave the same 300 digit rows and eventual sign pattern for h ≥ 3,000. The paper uses the previously verified formulas through position six and studies the sharp thresholds, records and inversions.

[Original question](https://arxiv.org/pdf/2312.10910) · [Earlier seventh-term formula](https://github.com/FlareZ123/sniper/blob/a034344068268aa4cb1475bb9bfb613e2b14930d/problems/greedy-bh-quasipolynomial/im-results/seventh-term-full-quasipolynomial-agent25.md) · [First six terms and degree theorem](https://hexagonmath.org/2612.01603v1) · [Archived prefix proof](https://doi.org/10.5281/zenodo.25145392)

## Replay

Start with `python3 -IB seventh.py 91 92 245 246 2100` to print the first seven terms. `tables.py` checks the data embedded in `SeventhRows.lean` against the digit formulas. `SeventhCutoff.lean` treats all possible quasipolynomial periods. `SeventhDescent.lean`, `SeventhStreams.lean` and `SeventhRecords.lean` use the coefficient comparisons in `SeventhOrder.lean`. None assumes a compiled evaluation of the table. The identification with the greedy minimum is a computer-assisted argument in Section 2. Run `reproduce.py` with Python 3.10 or later and a C++20 compiler supporting signed 128-bit integers and signed-overflow checks. Set `CXX` to the compiler path if needed. The script writes fresh certificates in a new directory. The 200 in the affine verifier selects the producer’s preferred deductions. The actual lower endpoint of the test is 4. The inversion-density proof in Section 4 is written. The controls include deliberately corrupted leaves and a direct comparison with multiset sums.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker -v SeventhCutoff
lake env leanchecker -v SeventhDescent
lake env leanchecker -v SeventhOrder
lake env leanchecker -v SeventhRecords
lake env leanchecker -v SeventhRows
lake env leanchecker -v SeventhStreams
python3 -IB tables.py
python3 -IB controls7.py
python3 -IB records7.py
python3 -IB reproduce.py
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed arguments including the inversion calculation, wrote code and formal proofs, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
