# A four-coordinate conflict-checkable code

A code of length four over coordinate alphabets of size 27 has 1,296 words and minimum distance two. Pair compatibility is exact, and every pairwise consistent partial assignment extends to a codeword.

## Scope

The bound and extension properties concern this explicit finite code. There is no general asymptotic claim.

## Compared declarations

- [`FourTriples.interiorConflictCheckable`](Statement.lean)  
  The four-coordinate code has the indicated size, distance and extension properties.

## Sources and earlier formalizations

- Sarvesh Kapre. [Conflict-checkable codes beyond the half-Singleton bound](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/crypto-0096.md). Formalizes.
- [AICR 0096](https://aicr.info/c/0096/). Background.
- [Source paper for AICR 0096](https://eprint.iacr.org/2023/627). Background.
- [AICR public submission 0096](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/262). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/crypto-conjura.github.io/tree/113d3e7882175d95483330ea5dd37e0bc0ed2a1e/c/0096/lean). Original Lean files proposed in the public AICR contribution. The MIT notice for the AICR contributors is preserved.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
