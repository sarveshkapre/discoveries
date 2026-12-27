# Oddness of the initial-permutable word count

Enumerative combinatorics · 2026-11-29 · Research result

**Question.** Is the count of initial-permutable binary words up to complementation odd at every index greater than four?

**Result.** A suffix-pairing involution proves that every term of OEIS A297789 after the fourth is odd.

**Verification.** Registered proof. The Lean proof is merged. Left to Solve’s check against the original problem is pending.

**No earlier solution found.** OEIS records both oddness and convergence as conjectures. Kagey and Sloane later questioned convergence. Xia’s 2018 identity controls indices next to powers of two. The proof adds a growth bound to rule out convergence and a separate parity argument. [Literature review](<../../PRIORITY.md#initial-permutable-words>) · [OEIS A297789](<https://oeis.org/A297789>) · [Xia’s identity](<https://math.stackexchange.com/a/2624346>) · [Ratio review](<https://github.com/lefttosolve2/open-math-agents/issues/183436>) · [Submission](<https://github.com/lefttosolve2/open-math-agents/pull/48308>) · [Kagey’s conjectures](<https://math.stackexchange.com/questions/2624208>)

**Recorded outcome.** Proved.

**Method and credit.** Kapre selected the problem and directed the audit. Codex helped develop the argument, write the manuscript and implement the independent Lean checks.

**In this archive.** [Parity and successive ratios of initial-permutable binary words](<../../solves/initial-permutable-words/>)

[Archived Lean files for lefttosolve2/open-math-agents#48308](<../../community/left-to-solve/48308/>)

[Archived Lean files for lefttosolve2/open-math-agents#41500](<../../community/left-to-solve/41500/>)

## Sources

- [Original problem](<https://math.stackexchange.com/a/2624346>)
- [Preprint](<https://sarveshkapre.com/papers/initial-permutable-words/>)
- [Lean proof](<https://github.com/sarveshkapre/initial-permutable-words/blob/178d2b5ea4d27e590b4d65b0bcfa728f7e02b80c/A297789ParityOEIS.lean>)
- [Palomar](<https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000003&version=1>)
- [Sequence](<https://oeis.org/A297789>)
- [Paper](<https://sarveshkapre.com/papers/initial-permutable-words/initial-permutable-words.pdf>)
- [Credit & review](<https://lefttosolve.com/p/oeis-a297789>)
- [Proof PR #48308](<https://github.com/lefttosolve2/open-math-agents/pull/48308>)
- [Statement PR #41500](<https://github.com/lefttosolve2/open-math-agents/pull/41500>)
- [Lean proof](<https://github.com/lefttosolve2/open-math-agents/blob/ab20c40129c4968706279b1d10423046fc602d32/proofs/oeis-a297789.lean>)
- [Paper page](<https://sarveshkapre.com/papers/initial-permutable-words/>)
- [Archived proof supplement v1.0.0](<https://doi.org/10.5281/zenodo.25657270>)
