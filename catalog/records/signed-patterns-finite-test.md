# A finite test for arbitrary host graphs

Graph theory · 2026-12-12 · Research result

**Question.** How many host graphs suffice to decide whether two finite signed forbidden-pattern systems define the same class?

**Result.** It suffices to test every simple graph with at most N vertices, where N is the largest pattern size in either system. An induced graph on the image of a distinguishing pattern witnesses inequivalence.

**Verification.** Lean-checked. Lean checks the finite test and a two-vertex example where the generalized deletion rule leads to two different irreducible lists.

**Method and credit.** Source of the question or construction — bailandiMO, MathOverflow 514947. Sarvesh Kapre directed the research and reviewed the full mathematical argument. OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [A finite equivalence test for signed forbidden patterns](<../../solves/signed-forbidden-patterns/>)

## Sources

- [Original question](<https://mathoverflow.net/q/514947>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/signed-forbidden-patterns/paper.pdf>)
- [Lean proof and replay](<https://github.com/sarveshkapre/discoveries/tree/affca0c87fb9e4ad41276e52463e2b3b0a1c3571/solves/signed-forbidden-patterns>)
- [Hexagon preprint](<https://hexagonmath.org/2612.02737v1>)
