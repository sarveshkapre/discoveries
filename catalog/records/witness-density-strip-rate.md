# The exact exponential rate of witness density in a strip

Extremal combinatorics · 2026-12-13 · Research result

**Question.** How fast can the fraction of rises without a witness decay as the allowed width of a closed unit walk increases?

**Result.** The exact exponential base is 3/5. In width at most h+3 the infimum is between (3/5)^h / 5 and (3/5)^h, even for arbitrarily long closed walks.

**Verification.** Registered proof. Strip.sharp proves the optimal reciprocal base 5/3. Strip.strip_upper and Strip.Build.realize give the finite bounds. The paper derives the limit. Chardine’s Conjecture 7.3 remains open. Independent review and priority are unconfirmed.

**No earlier match for this finding.** AFTD supplied the construction, a Fibonacci estimate and the rate question. The matching lower bound pins down the exponential base 3/5. The unrestricted witness inequality is a different question. [Literature review](<../../PRIORITY.md#witness-density-strip-rate>) · [Original question](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/>) · [AFTD’s estimate](<https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/>) · [Chardine](<https://arxiv.org/abs/2612.03291>) · [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&version=1>)

**Method and credit.** AFTD posed the question in §5, gave the construction and identified the candidate factor 3/5. Counting a forced pair of rises in each witness window gives a universal bound. A sharper analysis of AFTD’s construction meets its exponential rate. Sarvesh Kapre directed the research. OpenAI Codex developed the argument, wrote the proofs and tests and drafted the preprint.

**In this archive.** [The exact exponential rate of witness density in a strip](<../../solves/witness-density/>)

## Sources

- [Preprint v1](<https://github.com/sarveshkapre/discoveries/blob/1d74da6e29494ff13c14a8e352520304b138392d/solves/witness-density/paper.pdf>)
- [Lean proof package](<https://github.com/sarveshkapre/discoveries/tree/1d74da6e29494ff13c14a8e352520304b138392d/solves/witness-density>)
- [AFTD’s construction and §5 question](<https://rainwangphy.github.io/aftd-platform/blog/2026-12-09-arxiv-2612-03291-5/>)
- [AFTD’s Fibonacci estimate](<https://rainwangphy.github.io/aftd-platform/d/recaman_strip_unwitnessed_rise_fibonacci_bound/>)
- [Chardine, Conjecture 7.3](<https://arxiv.org/abs/2612.03291>)
- [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000167&version=1>)
