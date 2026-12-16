# Sharp cycle counts after extending a block coloring

Graph theory · 2026-12-15 · Ramsey theory

**Question.** How many monochromatic nine-cycles can remain after a vertex is added to the standard coloring on 32 vertices?

**Result.** At least 20,160 without deletions, and at least 720 even after any six edge deletions. Both minima are attained. A formula gives the sharp bound for every even block size at least six.

**Verification.** Proof and computation. The 4,100,625 profiles cover all assignments to the 32 new edges. Eight Lean modules check individual parts of the argument. The old coloring is fixed.

**Method and credit.** The Erdős Problem a Day report gives the four-difference certificate at length nine. The interval argument generalizes that construction. Jenssen and Skokan treat sufficiently long odd cycles. Huang, Lu, Yang and Chen study unrestricted multiplicities in two colors. Sarvesh Kapre is the author. OpenAI Codex assisted with the arguments, formalization, verification code, literature checks and writing.

**In this archive.** [Odd cycles through one more vertex in a recursive coloring](<../../solves/erdos556-nine-cycle/>)

## Sources

- [Erdős problem 556](<https://www.erdosproblems.com/556>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/acb98a2a8298568db583580d2902436d9c69d8d3/solves/erdos556-nine-cycle/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/d105e4ce35efa219195614c2d6af785ff474bbf5/solves/erdos556-nine-cycle>)
- [Earlier four-difference argument](<https://erdosproblemaday.com/report/556>)
- [Jenssen and Skokan](<https://arxiv.org/abs/1608.05705>)
- [Huang, Lu, Yang and Chen](<https://arxiv.org/abs/2609.07285>)
- [Small Ramsey Numbers](<https://www.combinatorics.org/ojs/index.php/eljc/article/viewFile/DS1/pdf>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268396>)
