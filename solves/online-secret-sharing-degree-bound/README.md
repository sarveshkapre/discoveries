# Online secret sharing below the degree bound

Sarvesh Kapre · 1 January 2027 · Author preprint

[Paper](paper.pdf) · [Download source and Lean proofs](https://raw.githubusercontent.com/sarveshkapre/discoveries/main/solves/online-secret-sharing-degree-bound/source-and-lean.zip) · [BibTeX](citation.bib) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2701.online-secret-sharing-degree-bound)

A dealer hands out shares one person at a time. After the first five people arrive, only one pair can recover the secret. Two different endings to the same story now demand different things from the shares already in their hands. For seven people, a limit of 1.85 secret units per share leaves at most 2.8 units of joint uncertainty in that pair after conditioning on the other three early shares. One ending requires at least three.

## How much can the dealer save?

[Csirmaz and Tardos](https://arxiv.org/pdf/1402.1368#page=17) asked how far the first-fit bound can be lowered. If each person belongs to at most d minimal qualified groups, first-fit needs at most d units of secret entropy per share. They already proved a strict improvement. For unrestricted group sizes their guaranteed saving can be exponentially small.

For n people, the best saving guaranteed across all degree caps d ≥ 2 is 1/(2n) + O(1/n²) in secret units, or 1/(4n) + O(1/n²) as a fraction of the cap. The rule may depend on d. The leading terms hold both for one rule covering all families at a given cap and for a dealer who knows the family but cannot identify the arrivals.

For n ≥ 7, an additive saving works at all caps if and only if it works at cap two. At seven people, 1/8 is exact for pairs. Allow larger groups and a single rule covering all families at cap two can save at most 4/33. The paper leaves the exact general nonlinear value open.

## Check the proof

Unpack [the ZIP](https://raw.githubusercontent.com/sarveshkapre/discoveries/main/solves/online-secret-sharing-degree-bound/source-and-lean.zip) and enter its `anc` directory. The same files are [browsable here](anc/). With Python 3.10 or later run

```sh
python3 -IB verify.py --finite
```

This verifies the files against the saved Lean replay and reruns 12 finite checks. For a fresh kernel replay, follow [the dependency and replay instructions](anc/README.txt) with Lean 4.33.1 and the [pinned dependencies](anc/lean/dependency-pins.json).

- [Policy.lean](anc/lean/Sharing/Model/Policy.lean) specifies what the dealer can see.
- [Limits.lean](anc/lean/Sharing/Results/Limits.lean) proves `additive_limits` and `relative_limits`.
- [DegreeTwo.lean](anc/lean/Sharing/Results/DegreeTwo.lean) contains the reductions for both models.
- [Examples.lean](anc/lean/Examples.lean) applies the results. [Audit.lean](anc/lean/Audit.lean) lists the axiom checks.

The recorded replay covers 216 modules and 83 axiom reports. The checks include 15 successful applications and 15 changed statements for which the original proof terms fail. The written argument on page 16 about padding groups, the interpretation of the model and priority require separate reading.

The [LaTeX source](main.tex) and [figures](figures/) are included. [source.json](source.json) records the paper and archive hashes. This work extends the discussion beyond the [six-person path and seven-person cycle](../online-path-cycle/).

## Contributions

Sarvesh Kapre set the research direction. OpenAI Codex developed the constructions and proofs, wrote the formalization and checks, and prepared the manuscript and figures.
