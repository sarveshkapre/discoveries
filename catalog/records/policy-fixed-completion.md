# The cost of preserving one set of decisions

Combinatorics · 2026-12-15 · Discrete optimization

**Question.** How many lookups can a single assignment of the free cells save across all missing coordinates?

**Result.** On 6,008 matched cell–direction pairs, the archived count is 3,747. One optimized completion per grid needs 3,404 and separate completions need 3,303. The shared penalty is 101.

**Verification.** Lean and enumeration. Lean checks the optima for the supplied fibers. Python checks 1,387,456 completions across all 166 grids. The archived directional counts determine a unique completion on 122 of 165 matched grids.

**Method and credit.** The numerical grids derive from CedarBench and AutoCedar by Vatsa, Shome, Zhou and Eiers. See the Apache 2.0 notice. General hypergraph cuts follow Lawler and the treatment by Veldt, Benson and Kleinberg. The paper also discusses rough sets, realizability, support minimization and the classical partition problem. Sarvesh Kapre directed the study. OpenAI Codex assisted with the constructions, proofs, formalization, enumeration and writing.

**In this archive.** [The cost of sharing a completion across missing coordinates](<../../solves/selective-policy-observation/>)

## Sources

- [AutoCedar study](<https://arxiv.org/abs/2607.03656>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/683891312a32376129be209edb4fc32ceef52886/solves/selective-policy-observation/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/1e70555aed7439a1f636525d63f080198c835028/solves/selective-policy-observation>)
- [CedarBench](<https://github.com/neselab/cedarbench/tree/26539202f02af19466002cecc3db42fbada40702>)
- [AutoCedar](<https://github.com/neselab/cedar-synthesis-engine/tree/a0cf180977d799cf943514b67ffc260fc579b9a5>)
- [Lawler on cutsets](<https://doi.org/10.1002/net.3230030306>)
- [Hypergraph cuts](<https://arxiv.org/abs/2001.02817>)
- [Rough sets](<https://doi.org/10.1007/BF01001956>)
- [Realizability](<https://doi.org/10.1109/IRI.2019.00047>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25657334>)
