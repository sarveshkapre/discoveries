# When an allowance can be safely reissued

Combinatorics · 2026-12-15 · Accounting

**Question.** Can all the unused balance be granted again?

**Result.** For settled spending s and a maximum of E further old charges, a grant q is safe exactly when s + E + q ≤ B, provided the two maxima can occur together.

**Verification.** Proof. A shared bottleneck can make a sum of separate maxima too conservative.

**Method and credit.** The models use classical flow and greedy matching results. Balegas and collaborators give context for escrow accounting. The conclusions depend on the stated transition rules. There is no claim about an implementation in service. Sarvesh Kapre is the author. OpenAI ChatGPT and OpenAI Codex contributed to the models, arguments, proofs, code, quantitative comparison and manuscript.

**In this archive.** [Comparing delayed charges under a budget for extra capacity](<../../solves/proofbox-accounting/>)

## Sources

- [Numeric invariants](<https://arxiv.org/abs/1503.09052>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/665a31938ae0ceb794bab243ee64c7db4ba1738f/solves/proofbox-accounting/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/211bd501a95666948102c6ddf3755129bebf8d66/solves/proofbox-accounting>)
- [Ford and Fulkerson on network flow](<https://doi.org/10.4153/CJM-1956-045-5>)
- [Hannula on set functions](<https://doi.org/10.4230/LIPIcs.ICDT.2024.19>)
- [Edmonds on the greedy algorithm](<https://doi.org/10.1007/BF01584082>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25269005>)
