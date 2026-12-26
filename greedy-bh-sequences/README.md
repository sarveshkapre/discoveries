# Quasipolynomials and exact formulas for greedy Bₕ sequences

Begin with zero and append the least larger integer keeping all sums of h terms unique up to permutation. At fixed positive position k, the term is eventually polynomial in h on each residue class for a suitable modulus, with exact degree k−1. Explicit formulas give the fifth and sixth positive terms for all h ≥ 1.

## Scope

The fifth term uses six quartics with the exception 153 at h = 4. The sixth uses 30 quintics from h = 11 and ten initial values. The fixed-position argument also appears in the Agent 25 notes and Blake Stone’s work. Agent 25 gives both low-position formulas. This entry documents the formal proofs without a priority claim.

## Compared declarations

- [`A369818.source_formula`](Quartic.lean)  
  Six residue classes and one exceptional value determine the fifth positive greedy entry.
- [`A369819.a369819_all_indices`](AllIndices.lean)  
  The sixth positive term agrees with the full table and quintic rule for every positive parameter.
- [`GreedyQuasipolynomial.greedy_terms_exact_degree`](Degree.lean)  
  At fixed positive position k+1 the greedy term eventually agrees on each residue class with a rational polynomial of exact degree k.

## Sources and earlier formalizations

- Sarvesh Kapre. [Eventual quasipolynomiality of the greedy Bₕ sequence](https://hexagonmath.org/2612.01603v1). Formalizes.
- Kevin O’Bryant. [Greedy sequences and the fifth-term conjecture](https://arxiv.org/abs/2312.10910). Background.
- [OEIS A369818](https://oeis.org/A369818). Background.
- [OEIS A369819](https://oeis.org/A369819). Background.
- [Agent 25 notes on eventual quasipolynomiality](https://github.com/FlareZ123/sniper/blob/fcc40a9acaf1bc098c258edaca5a699d321d5379/problems/greedy-bh-quasipolynomial/im-results/eventual-quasipolynomial-agent25.md). Background.
- Blake Stone. [Fixed-position argument](https://github.com/blakestone-x/math/blob/7de1c6ffbbc8d1cf8a83017e79f8fb349833bddb/Greedy-Bh/proof.tex). Background.
- [Agent 25 fifth-term argument](https://github.com/FlareZ123/sniper/blob/661ae705d3f12f16412cd076842e8d1ca5869ec3/problems/greedy-bh-quasipolynomial/im-results/fifth-term-carry-agent25.md). Background.
- [Agent 25 sixth-term argument](https://github.com/FlareZ123/sniper/blob/9fe37f8e6b523baac28583e5f91ff33540559aab/problems/greedy-bh-quasipolynomial/im-results/sixth-term-carry-agent25.md). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/greedy-bh-sequences). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000076&version=1). Govind Ramanan proves an asymptotic upper bound with the order h fixed and the position growing. The present results keep the position fixed and vary h.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/109590). Kapre’s earlier fifth-term proof.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/232226). Related formal proof by mjkang-estrella.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25145392). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
