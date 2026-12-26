# An exact one-sided clean-gate bound for a six-row grid

For a specified grid of six points and eleven lines, the smallest binary AND/OR circuit has 29 gates when each output-relevant AND must be silent on forbidden input pairs touching one chosen side. A smaller circuit would require particular patterns of internal activation and subsequent suppression.

## Scope

The theorem uses the displayed thirty-input bank and the one-sided silence condition. It does not exclude unrestricted 28-gate circuits or prove the separate two-live-row reduction. The archived inspection of an upstream binder and the discussion repair are omitted. Amritpal Nijjar introduced the grid. Solareyon discussed a related two-bit condition on a different graph.

## Compared declarations

- [`GridResult.exact_clean_minimum`](GridSide.lean)  
  The minimum is 29 gates if every output-relevant AND is silent on every forbidden two-bit input.
- [`GridSideWitness.exact_one_side_minimum`](GridSide.lean)  
  The same sharp minimum holds when silence is required only on forbidden pairs meeting a chosen side.
- [`GridSideWitness.kinds_required`](GridSide.lean)  
  With at most 28 gates, positives and the fourteen diagnostics force a mixed violation or both kinds of same-side violations.
- [`GridSideWitness.fires_is_filtered`](GridSide.lean)  
  A live AND firing on a forbidden pair must feed a later AND that suppresses the signal.

## Sources and earlier formalizations

- Sarvesh Kapre. [Side witnesses and the clean-gate condition for L-meta-8277](https://github.com/sarveshkapre/pequalnp-proofs/blob/6309e7c129f4f3e95affe3f853e322450e8bcdf1/research/L-meta-8277/L_meta_8277_side_witness.lean). Formalizes.
- Amritpal Nijjar. [The grid reduction](https://github.com/open-goat/pequalnp-proofs/pull/10940). Background.
- Solareyon. [Related two-bit condition](https://github.com/open-goat/pequalnp-proofs/discussions/12644#discussioncomment-19897837). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/blob/6309e7c129f4f3e95affe3f853e322450e8bcdf1/research/L-meta-8277/L_meta_8277_side_witness.lean). The explicit grid definitions and proofs are extracted from the archived side-witness development.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/tree/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP/Defs). Circuit semantics, wire access and the binary AND/OR model.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/blob/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP/Outside/L_meta_6973.lean). Earlier circuit lemmas on wire evaluation or monotonicity.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/blob/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP/Outside/L_meta_8029.lean). Earlier circuit lemmas on wire evaluation or monotonicity.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
