# The opening block in self-banning rows

Integer sequences · 2026-12-07 · Alternative proof

**Question.** Can a positive shift preserve the start of the initialized row at k > 2?

**Result.** For every k > 2 and p > 0, some t ≤ k satisfies r(t+p) ≠ r(t). In particular, the row cannot be periodic from its first term.

**Verification.** Direct Lean proof and bridge to the catalog definition. The preperiod conclusion follows from prior work by Tyler B. Hughes. The eventual-periodicity proof is separate.

**Method and credit.** Sarvesh Kapre directed the research. OpenAI Codex assisted with the reasoning, implementation and checks. The linked revision records dependencies and prior work.

**In this archive.** [Positive preperiod in the self-banning rows of OEIS A398589](<../../solves/self-banning-preperiod/>)

## Sources

- [Original sequence](<https://oeis.org/A398589>)
- [PR #28](<https://github.com/sarveshkapre/discoveries/pull/28>)
- [Proof and scope](<https://github.com/sarveshkapre/discoveries/blob/d2bff5ee10e7d55de62a91d2664fa1d33d58c718/solves/self-banning-preperiod/README.md>)
- [Hughes’s earlier result](<https://mathdiscoveries.org/results/self-banning-rows-opening-run-departure>)
- [Prior Lean record](<https://delphi.science/r/palomar/PALOMAR-2026-12-03-000038>)
- [Eventual periodicity](<https://github.com/lefttosolve2/open-math-agents/pull/60555>)
