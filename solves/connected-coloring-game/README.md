# An unbounded cost of connected play in the graph coloring game

Sarvesh Kapre · December 15, 2026 · v1.0.0

[Paper](paper.pdf) · [TeX](paper.tex) · [BibTeX](citation.bib) · [Proof files at a pinned revision](https://github.com/sarveshkapre/discoveries/tree/4dd0054f2664a38c897c30fef845dd52d868bae0/solves/connected-coloring-game) · [Verification](replay.txt)

Archived software DOI [10.5281/zenodo.25267816](https://doi.org/10.5281/zenodo.25267816) · [Download the proof ZIP](https://zenodo.org/records/25267816/files/connected-coloring-game-lean-v1.0.0.zip?download=1)

For any fixed nonempty graph H, there are connected base graphs whose corona with H needs n + 1 colors in connected play while a fixed number depending only on the order of H suffices in ordinary play. Alice starts in both games. The construction adds an unequal number of local neighbors to the two sides of a crown.

The written proof gives both strategies, including a Bob win at each palette from 1 through n. For H with one vertex and n = 61, the resulting graph has 736 vertices. Alice wins the ordinary game with 60 colors. Connected play needs exactly 62. Six Lean modules verify component lemmas. A Python simulator checks sample plays. The complete theorem is proved in the paper.

Daša Mesarič Štesl posed both questions and developed the crown and parity arguments for related games. Lawrence Hollom gave the earlier four-versus-five example. The added neighbors allow Alice to reserve colors before engaging the crown, while the even attachments preserve Bob’s connected replies.

[Mesarič Štesl, Question 1](https://arxiv.org/html/2610.29650v1#S4) · [Crown and parity arguments](https://arxiv.org/abs/2610.29650v1) · [Hollom’s example](https://doi.org/10.1016/j.dam.2024.01.007)

## Replay

Run from a fresh copy with Python 3.10 or later, assertions enabled, and a C++17 compiler. The six Lean modules check the graph and size formulas, cut-vertex access, pairing and parity, reservation and probe lemmas, and the endgame counts. The game arguments connecting these facts are in the paper. The 776 simulations in [samples.txt](samples.txt) include seeded play and deliberately selected replies. They test implementation behavior. The separate [finite games](games.txt) give four columns after the parameters, ordinary at k and k + 1 followed by connected at k and k + 1. Here k = 4 on bridges and k = 3 on paths. A 1 is an Alice win. The direct and reduced minimax runs agree. The old caps of −1 in [historical.txt](historical.txt) were inconclusive. The five original search programs and 17 sets of saved candidates are in [the historical directory](originals/historical/).

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The source modules compiled in a clean directory with the pinned libraries. Each kernel check ran separately. To reproduce those checks with Lake, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownAccess
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownBudget
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownFamily
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownGuard
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownPairing
lake env lean --tstack=65536 -j1 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" -v CrownTransitions
python3 -IB strategy.py
c++ -std=c++17 -O3 small.cpp -o small
./small reduce > short.txt
cmp short.txt games.txt
c++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all small.cpp -o direct
./direct direct > full.txt
cmp full.txt games.txt
python3 -IB prior.py > old.txt
cmp old.txt historical.txt
```

## Authorship

Sarvesh Kapre is the author. OpenAI Codex assisted with the construction, proof strategies, formalization, code, prior-work checks and writing. The original code has an [MIT license](LICENSE). The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license applies to the paper. Dependencies retain their own licenses. This author preprint makes no claim of priority or peer review.
