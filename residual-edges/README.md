# A repeated-read bound for circuits with three residual edges

For a minimum AND/OR circuit in top form computing the graph function of a bipartite graph without four-cycles, suppose exactly three edges remain outside the top products. For every matching the number of repeated wire reads is at least the edge count plus the matching size minus the number of distinct primary inputs read. This covers both touching and disjoint residual edges.

## Scope

A matching joins a set S of vertices to distinct neighbors outside S. Repeated reads count occurrences of gate inputs beyond their first use. The subtraction is on natural numbers. The disjoint case was publicly proved first by Amritpal Nijjar. The present proof combines an independent analysis of six gate orders with the earlier touching case. It uses 24 LRAT refutations. It makes no claim for four or more residual edges.

## Compared declarations

- [`DisjointEdgeBound.two_touching_and_one_separate`](TwoTouching.lean)  
  Amritpal’s repeated-read inequality holds when the three residual edges are two touching edges and one disjoint edge.
- [`DisjointEdgeBound.failure_requires_three_disjoint`](TwoTouching.lean)  
  Under the displayed hypotheses, failure with three residual edges forces those edges to be pairwise disjoint.
- [`ThreeMatchingBound.pairwise_disjoint`](ThreeMatchingBound.lean)  
  Every matching satisfies the bound when the three residual edges have disjoint endpoints. Amritpal Nijjar posted the first public proof of this case.
- [`ThreeMatchingBound.all_three`](ThreeMatchingBound.lean)  
  Every matching satisfies the repeated-read bound for every configuration of exactly three residual edges.

## Sources and earlier formalizations

- Sarvesh Kapre. [Wire reuse with three residual edges](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/catalog/records/pnp-guide-three-residual-edges.md). Formalizes.
- [Research guide on repeated reads and residual edges](https://sarveshkapre.com/projects/p-vs-np/counting-wire-reads/). Formalizes.
- [Problem source on repeated reads and residual edges](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19908366). Background.
- [Public result on repeated reads and residual edges](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19910607). Formalizes.
- [Related result on repeated reads and residual edges](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19909693). Background.
- [Related result on repeated reads and residual edges](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19909204). Background.
- Sarvesh Kapre. [Repeated reads for three disjoint residual edges](https://github.com/sarveshkapre/pequalnp-proofs/tree/c64a08228cb6ef65a0486d85a4970f2c6ef0a7d3/research/L-meta-17625/overlap-next/three-independent). Formalizes.
- Amritpal Nijjar. [First public proof of the disjoint case](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19911352). Independently-proves.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/8ad50440ecd2520a5e3c727f7b1a19f079cac700/research/L-meta-17625). The original proof and its 18 archived LRAT refutations. Here each trace is embedded verbatim as a string, eliminating the tactic’s file read.
- [Earlier Lean work](https://github.com/open-goat/pequalnp-proofs/tree/e6bfe1a56efc768d244627b78f175b18de1acd6f/lean/PEqualNP). The circuit definitions and earlier results L-meta-1491, 7465, 8005 and 8103 are used at this revision.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/c64a08228cb6ef65a0486d85a4970f2c6ef0a7d3/research/L-meta-17625/overlap-next/three-independent). This independent development covers six gate orders. Each certificate is embedded as a literal in its source file and replayed in Lean.
- [Earlier Lean work](https://github.com/Amritpal-Nijjar/pequalnp-proofs/tree/694c3b11cae7c3b398821d768ea817e933719114/research/disjoint-edges-and-five-inputs/disjoint). Amritpal Nijjar posted the disjoint-case proof first. His argument uses masks and flags. This independent route models which earlier wires each of the four gates reads.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
