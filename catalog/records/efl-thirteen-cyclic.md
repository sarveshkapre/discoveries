# Cyclic pair colorings at order thirteen

Combinatorics · 2026-12-15 · Hypergraph coloring

**Question.** Can the colors of all two-point blocks come from a single labeling, even when larger blocks must be colored too?

**Result.** Yes. On every design with thirteen points one can number the points modulo thirteen, color each pair block by addition and extend to all large blocks. This implies both the linear hypergraph and clique statements at order thirteen.

**Verification.** Finite verification. A coloring was directly verified for each of 8,764,098,353 representatives. The Lean theorem assumes the census conditions. The general conjecture remains outside this result.

**Method and credit.** Kang, Kelly, Kühn, Methuku and Osthus proved the result at sufficiently large orders. Kirchweger, Peitl and Szeider covered orders through twelve and two ranges at thirteen. The construction uses McKay’s canonical construction path method. The number of classes agrees with Mousa’s simple rank-three matroid count after adding the single line. Sarvesh Kapre is the author. The earlier study used AI assistance. OpenAI Codex developed the full enumeration, two-point extension calculation, checks and formalization and assisted with the argument and drafting.

**In this archive.** [A cyclic pair coloring for every linear space on thirteen points](<../../solves/efl-thirteen-points/>)

## Sources

- [Erdős problem 19](<https://www.erdosproblems.com/19>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/6a6bd28e3dc3e9dba568db43dd05d7b0f53dcead/solves/efl-thirteen-points/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/ab734e69f86c7f07f2a6d3963dc36871cec6a238/solves/efl-thirteen-points>)
- [Large-order theorem](<https://doi.org/10.4007/annals.2023.198.2.2>)
- [SAT 2023](<https://doi.org/10.4230/LIPIcs.SAT.2023.13>)
- [3-uniform case](<https://mathdiscoveries.org/results/erdos-faber-lovasz-small-n>)
- [McKay](<https://doi.org/10.1006/jagm.1997.0898>)
- [Mousa](<https://arxiv.org/abs/2612.14521>)
- [Labeled spaces](<https://oeis.org/A056642>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25649717>)
