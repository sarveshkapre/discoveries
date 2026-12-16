# Why the proposed square-root blocks cannot work

Graph theory · 2026-12-15 · Hereditary costs

**Question.** Can arbitrarily high chromatic numbers occur in blocks of order at most t² when every induced subgraph on s vertices costs at most s/t?

**Result.** No. For t ≥ 4 these blocks need at most four colors. Order at most tʳ gives at most 2r colors for integer r ≥ 2. Below t²/2 three colors suffice.

**Verification.** Lean-checked correction. The earlier sufficient condition is impossible. This does not settle the square-root rate by itself. The assertion for every divergent rate has a separate disproof.

**Method and credit.** The generation uses the method of Brandt, Brinkmann and Harmuth. The tables are finite. GPT-6 Astra exhibited a diverging rate that refutes the universal statement in Erdős 74. The proof here addresses a different finite hypothesis. Sarvesh Kapre used OpenAI Codex to develop and check arguments, write and run the enumerations, formalize supporting results and draft the paper.

**In this archive.** [Edge bipartization in small triangle-free graphs and in Mycielski cycles](<../../solves/triangle-free-cut-obstructions/>)

## Sources

- [Erdős 23](<https://www.erdosproblems.com/23>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/b067e4e49ab963ab3adc8597b0b9f63a414bfe2d/solves/triangle-free-cut-obstructions/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/1b0e5135b28e9dccb2f949441916f468ad19a05c/solves/triangle-free-cut-obstructions>)
- [Maximal triangle-free graphs](<https://caagt.ugent.be/mtf/>)
- [House of Graphs counts](<https://houseofgraphs.org/MTF>)
- [Connected graph counts](<https://oeis.org/A024607>)
- [Balogh, Clemen and Lidický](<https://arxiv.org/abs/2103.14179>)
- [Rödl and Tuza](<https://doi.org/10.1016/0095-8956(85)90066-8>)
- [Erdős 74](<https://www.erdosproblems.com/74>)
- [External disproof](<https://github.com/tadamcz/erdos74/tree/e127ee587c7c91267eecdb3569443d2b0ad64b52>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269410>)
