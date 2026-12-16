# Exactly how many fibers can 16-cycles miss?

Graph theory · 2026-12-15 · Three-sheet covers

**Question.** In an arbitrary three-sheet cover of this graph, how many base vertices have a lift on a 16-cycle?

**Result.** At least 17 of 24, and exactly 17 is possible. Two exceptional patterns up to rotation and negation miss seven or three fibers.

**Verification.** Computer-assisted proof. A rooted binary rank check reduces the signs to two cases. Each search covers all 1,594,323 ternary assignments, followed by direct cycle checks on the remaining graphs.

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
