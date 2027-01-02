# Online secret sharing below the degree bound

Secret sharing · 2027-01-01 · Research result

**Question.** How much smaller can every share be if the dealer must hand it out before seeing who arrives next?

**Result.** For n people, the best saving guaranteed across all degree caps d ≥ 2 is 1/(2n) + O(1/n²) in secret units, or 1/(4n) + O(1/n²) as a fraction of the cap. The rule may depend on d.

**Verification.** Lean checks the two leading terms and the reduction to cap two. The exact saving at each higher cap remains open here. The paper is a preprint.

**Method and credit.** Sarvesh Kapre set the research direction. OpenAI Codex developed the constructions and proofs, wrote the formalization and checks, and prepared the manuscript and figures.

**In this archive.** [Online secret sharing below the degree bound](<../../solves/online-secret-sharing-degree-bound/>)

## Sources

- [Problem source](<https://arxiv.org/abs/1402.1368>)
- [Paper](<https://sarveshkapre.com/papers/online-secret-sharing-degree-bound/>)
- [Lean sources](<https://github.com/sarveshkapre/discoveries/tree/main/solves/online-secret-sharing-degree-bound/anc/lean>)
- [Source and Lean package](<https://raw.githubusercontent.com/sarveshkapre/discoveries/main/solves/online-secret-sharing-degree-bound/source-and-lean.zip>)
- [alphaXiv AI Track](<https://www.alphaxiv.org/abs/2701.online-secret-sharing-degree-bound>)
