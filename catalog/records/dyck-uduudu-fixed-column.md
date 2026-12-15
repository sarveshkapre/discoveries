# A forest derivation of the fixed-column asymptotic

Combinatorics · 2026-12-13 · Alternate proof

**Question.** How many Dyck paths contain a fixed number k of copies of UDUUDU, counting overlaps?

**Result.** The number is asymptotic to c₀ λᵏ dⁿ n^(k−3/2) / k!, with d about 3.882159 and positive constants c₀ and λ.

**Verification.** Algebra checked in Lean. Peter Master’s public derivation gives the same constants. Singularity analysis is written out in the paper.

**Method and credit.** Alois P. Heinz submitted the array and Václav Kotešovec conjectured the asymptotics. Peter Master with OpenAI Codex gave a public cluster proof including the leading constants. The forest calculation recovers that result by a different route. Sarvesh Kapre directed the study. OpenAI Codex developed arguments, wrote the Lean proofs and verification code and drafted the manuscript.

**In this archive.** [Counting UDUUDU in Dyck paths with ordered forests](<../../solves/dyck-path-occurrences/>)

## Sources

- [Original question](<https://oeis.org/A243366>)
- [Preprint](<https://github.com/sarveshkapre/discoveries/blob/53164121a40f75e73bea4b349a3001dbed7fdb6e/solves/dyck-path-occurrences/paper.pdf>)
- [Lean proofs](<https://github.com/sarveshkapre/discoveries/tree/5ae691366a525e9784149cd5d404ad72cecd915e/solves/dyck-path-occurrences>)
- [Peter Master’s proof](<https://github.com/pmaster/math-notes/blob/40f67028fee955ac3222a2611a90af3b71f42087/notes/dyck-paths-uduudu/README.md>)
- [General results on marked paths](<https://doi.org/10.1007/s00453-019-00623-3>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25227823>)
