# A six-fifths bound for witnessed rises and the growth of Recamán’s sequence

Sarvesh Kapre · December 13, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/ee4fab56179b8a9608046deba53344b207512499/solves/witnessed-rise-bound) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25269417](https://doi.org/10.5281/zenodo.25269417) · [Download the proof ZIP](https://zenodo.org/records/25269417/files/witnessed-rise-bound-lean-v1.0.0.zip?download=1)

In any finite walk with unit steps, the number of witnessed rises is at most six fifths of the number of descents. Chardine’s transfer theorem then gives limsup a(N)/N² ≤ 1/22 for Recamán’s sequence. The sharper one-for-one bound holds when all descent heights are distinct.

Lean checks the reverse search, the distinct-height case and the transfer to Recamán’s sequence. The large search relies on the Lean compiler. An independent C++ program expanded 463,131,062 nodes and agreed at every level with the saved counts.

Clément Chardine introduced the witness condition, the descent identity and the transfer theorem. AFTD obtained a four-thirds bound and a separate drawdown-two result. This paper leaves the general one-for-one conjecture open.

[Original question](https://arxiv.org/abs/2612.03291) · [Chardine’s formalization](https://github.com/eyusd/recaman-growth/tree/a4ead171af5be0f5cc199d4d7eadb16b3afcb75f) · [Four-thirds bound](https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-3/) · [Drawdown two](https://rainwangphy.github.io/aftd-platform/blog/2026-12-08-op-2872/)

## Replay

The default build covers the general search argument and the distinct-height result. The large computations use native_decide. The second independent run needs Clang or GCC with unsigned 128-bit integers. For the final transfer, obtain the linked recaman-growth revision separately and set CHARDINE to its checkout directory. The preparation script checks all six original files by SHA-256, substitutes two renamed conditional lemmas for Lean 4.33.1 and writes a new Recaman directory. Chardine’s code remains under Apache 2.0. No external code is bundled here.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source modules compiled in a clean directory with the pinned libraries. The replay lists the declarations and trust assumptions. For a fresh copy, run the following commands in this directory.

```sh
lake exe cache get
lake build
export LEAN_PATH=".:$(lake env printenv LEAN_PATH)"
sh reproduce.sh
clang++ -std=c++17 -O3 -Wall -Wextra independent.cpp -o independent
./independent 4 > rebuilt4.txt
./independent 5 > rebuilt5.txt
cmp q4.txt rebuilt4.txt
cmp q5.txt rebuilt5.txt
python3 -IB audit.py
python3 -IB prepare_chardine.py "$CHARDINE"
for m in Recaman/Sequence Recaman/Game Recaman/Window Recaman/Growth Recaman/Balance Recaman/Dial Transfer Endpoint
do
    lean -j1 -o "$m.olean" "$m.lean" || exit 1
    leanchecker -v "$(echo "$m" | tr / .)" || exit 1
done
```

## Authorship

Sarvesh Kapre directed the study. OpenAI Codex developed the arguments, wrote the new programs and formal proofs, and drafted the manuscript. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
