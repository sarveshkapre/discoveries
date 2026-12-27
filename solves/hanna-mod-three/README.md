# Two modulo-three classifications for Hanna’s logarithmic recurrence

**Literature update.** A September 13 TruReTuring note on the modulo-eight conjecture explicitly derives F = x + F³ and proves uniqueness, giving this modulo-three rule. Kapre supplies a separate all-index Lean proof. Volkopat also preceded the companion A397245 result. [Comparison and sources](../../PRIORITY.md#oeis-a396846-mod-three)

[Paper](paper.pdf) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25665280) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.hanna-logarithmic-recurrence-modulo-three) · [Paul D. Hanna, OEIS A396846 and A397245](https://oeis.org/A396846)

A396846 is 1 at powers of three and 0 elsewhere modulo three. For A397245, a shift by two reveals the residue.

Volkopat’s earlier proof covers both nonzero companion residues. The separate Lean files here check A396846 and the residue-two criterion for A397245. The written argument treats every residue.

[Source](paper.tex) · [A397245](https://oeis.org/A397245) · [Earlier proof by Volkopat](https://github.com/lefttosolve2/open-math-agents/pull/33222) · [Lean statements and replay instructions](../hanna-factorial-limit/README.md)

The formalization is shared with the existing sequence package. The factorial limit is a different result.

Sarvesh Kapre directed the study with assistance from OpenAI Codex.
