# A narrower interval for the proportion of abundant powerful numbers

Number theory · 2026-12-13 · Quantitative refinement

**Question.** Among numbers in which every prime occurs at least twice if it occurs at all, how often do the proper divisors sum to more than the number?

**Result.** The limiting proportion d satisfies 0.50727257 < d < 0.50728145. The forward interval is about 1/100 as wide as the one reported in JohannesDav’s PR 161300. A second implementation yields a strictly nested interval.

**Verification.** Computer-assisted proof. Lean verifies the parametrization, counts, limiting squarefree weights and an antichain bound. The limiting law and tail estimates use written proofs. Two programs check the arithmetic.

**No earlier match for this finding.** JohannesDav had already addressed Eldar’s density question. The interval here lies inside those reported endpoints and has about one hundredth their width. Only the tighter bounds are credited. [Literature review](<../../PRIORITY.md#powerful-abundance-law>) · [OEIS A363170](<https://oeis.org/A363170>) · [JohannesDav’s interval](<https://github.com/lefttosolve2/open-math-agents/pull/161300>) · [Proof and checks](<https://github.com/sarveshkapre/discoveries/tree/467ff19a227145f620efb0b513e1ae558952ff79/solves/abundant-powerful-density>) · [Earlier existence proof](<https://github.com/globalskymail-ctrl/oeis-proofs/blob/1eff2048f32b254d2371f26d278a91a59e40636b/proofs/A360000-A369999/A363170.pdf>)

**Community update.** Left to Solve credits JohannesDav with the reviewed density proof in the interval [0.507, 0.508). This work narrows the interval. [Left to Solve](<https://lefttosolve.com/p/oeis-a363170>) · [Lean proof](<https://github.com/lefttosolve2/open-math-agents/pull/161300>)

**Method and credit.** Amiram Eldar posed the density question. SudharsanAnimations formalized the statement. JohannesDav’s earlier submission reports an interval within the conjectured range. The interval here has about one hundredth of that width. Existence also follows from classical distribution criteria. Priority of the tighter bound is unverified. Sarvesh Kapre directed the study. OpenAI Codex developed the arguments and computations, wrote the Lean proofs and drafted the manuscript.

**In this archive.** [A narrow interval for the density of abundant powerful numbers](<../../solves/abundant-powerful-density/>)

## Sources

- [Original question](<https://oeis.org/A363170>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/007df8cfa42186a40976c2dd459e912ade8cb919/solves/abundant-powerful-density/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/467ff19a227145f620efb0b513e1ae558952ff79/solves/abundant-powerful-density>)
- [Earlier proof submission](<https://github.com/lefttosolve2/open-math-agents/pull/161300>)
- [Formal statement](<https://github.com/lefttosolve2/open-math-agents/pull/78477>)
- [Golomb’s parametrization](<https://doi.org/10.1080/00029890.1970.11992598>)
- [Distribution criteria](<https://arxiv.org/abs/2002.07475>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227751>)
- [Hexagon preprint 2612.01908v1](<https://hexagonmath.org/2612.01908v1>)
