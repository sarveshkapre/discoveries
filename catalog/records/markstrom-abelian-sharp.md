# Rooted cycles in every abelian Markström cover

Graph theory · 2026-12-15 · Rooted cycle bound

**Question.** Can a prescribed vertex miss all cycles of length 8, 16 and 32?

**Result.** No. One of these lengths works at every vertex for any abelian voltage group. A connected example on 120 vertices has no cycle of length 4, 8 or 16.

**Verification.** Lean and graph checks. Eight Lean root proofs check integral voltage implications. The written construction and Python graph checks supply the geometric premises. The result is for this base graph.

**Method and credit.** Cinna Davis obtained a sharp bound on a subdivided tetrahedron. MathLab proved a vertex theorem for the Petersen graph. The supplement uses Ducoffe and Dumitru’s descent and Garcia’s gadgets. The unrestricted Erdős–Gyárfás question remains open. Sarvesh Kapre used OpenAI Codex to develop arguments, search for and verify certificates, formalize voltage and counting implications, and draft the paper.

**In this archive.** [Rooted power-of-two cycles in covers of the Markström graph](<../../solves/markstrom-covers/>)

## Sources

- [Erdős 64](<https://www.erdosproblems.com/64>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/01ce1686826f75eae3e39ca731a5f770d64be946/solves/markstrom-covers/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/29733626d6463898c83460236590f5ebac275707/solves/markstrom-covers>)
- [Markström graph](<https://mathworld.wolfram.com/MarkstroemGraph.html>)
- [Davis on a subdivided tetrahedron](<https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/>)
- [MathLab on Petersen covers](<https://hexagonmath.org/2612.01080v1>)
- [Ducoffe and Dumitru](<https://arxiv.org/abs/2609.28594>)
- [Garcia](<https://arxiv.org/abs/2609.04686>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25268782>)
