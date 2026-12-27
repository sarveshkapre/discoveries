# A local law for the sum of distinct multiplicities in a random partition

Probability and partitions · 2026-12-26 · Research result

**Question.** How often does the sum of the distinct positive multiplicities in a partition of 2n equal n?

**Result.** The far-tail estimate gives the leading constant proposed by Jovovic and a conditional fluctuation law for the number of ones.

**Verification.** Written local limit proof with the partition reduction checked in Lean. Author preprint. The paper proves two uniform point estimates, the requested far-right asymptotic and the limiting law for the count of ones under this constraint. The shift and exceptional cases of Lemma 2 have Lean proofs in multiplicity coordinates. The analytic estimates are conventional mathematics. The earlier weak limit is attributed to Part III of the ProveIt report.

**Earlier solution.** Shubham Milind Phal and Gemini’s December 7 Lean theorem gives the same leading constant and n^(−5/4) factor. Stone’s two-parameter estimate also covers the diagonal k = n. Kapre’s conditional law for the number of ones is a separate question. [Literature review](<../../PRIORITY.md#distinct-multiplicities>) · [OEIS A403226](<https://oeis.org/A403226>) · [Phal · oeis_a403226](<https://github.com/shubhamphal/oeis-a403226/blob/1a3545988b314280be1430c99cca8f0fd997aa36/OeisA403226.lean#L7978>) · [Stone · diagonal case](<https://github.com/blakestone-x/math/blob/a569134a77b879f956bdb66e84bd389beba37117/A403226/duplicate-frequency-penalty-1143/theorem.md>) · [ProveIt · background](<https://github.com/VladimirReshetnikov/ProveIt/blob/4163d271d0d7f44df80e3e89b5fca28ea66f0b59/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a373271-distinct-multiplicity-values/article.tex>)

**Method and credit.** Sarvesh Kapre directed the investigation and approved the preprint. OpenAI Codex developed the arguments, wrote the Lean proofs and checks, and drafted the paper under the author’s direction.

**In this archive.** [A local law for the sum of distinct multiplicities in a random partition](<../../solves/distinct-multiplicities/>)

## Sources

- [Jovovic, OEIS A403226](<https://oeis.org/A403226>)
- [Author preprint](<https://github.com/sarveshkapre/discoveries/blob/main/solves/distinct-multiplicities/paper.pdf>)
- [Proof and verification files](<https://github.com/sarveshkapre/discoveries/tree/main/solves/distinct-multiplicities>)
- [Paper and references](<https://sarveshkapre.com/papers/distinct-multiplicities/>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2612.distinct-multiplicities-random-partitions>)
