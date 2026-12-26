# Two-block riffle rank and optimal dyadic dictionaries

Shortening and dyadic cuts lower-bound the number of terms representing equality in the two-block riffle model over every field. On 32 symbols the dyadic argument requires at least 89 terms. For k independent targets and identity size t times 2^(k−1), the exact minimum width is t times (2^k − 1). On four symbols the rank is eight in characteristic other than two.

## Scope

The 32-symbol bound of 93 in the paper uses a written reduction for overlapping decoders via Mirandola and Zémor. The formal comparison gives 89. The four-symbol equality here assumes that two is nonzero. The binary-field case and the six-target translated-cube checks are separate. The PEqualNP definition is retained. The discussion credits tomatotomata for related upper bounds.

## Compared declarations

- [`RiffleLower.pair_dyadic`](ThreeLinear.lean)  
  Over any field, each admissible dyadic cut yields the stated rank lower bound.
- [`RiffleLower.pair_log_lower`](ThreeLinear.lean)  
  The deficit from three times the alphabet size is at most the binary logarithm plus two.
- [`RiffleLower.pair_dyadic_32`](ThreeLinear.lean)  
  The resulting unconditional formal lower bound at alphabet size thirty-two is eighty-nine.
- [`RiffleLower.pair_lower_all_fields`](ThreeLinear.lean)  
  Shortening to m coordinates yields the rank inequality for every field and every m from one through n.
- [`RiffleLower.pair_lower_near_three`](ThreeLinear.lean)  
  If 2n ≤ (m + 1)², the shortfall from 3n is at most 2m + 1.
- [`RiffleLower.rectangular_dyadic`](ThreeLinear.lean)  
  For j + 1 targets, the width is at least 2n − ⌊n / 2^j⌋.
- [`RiffleLower.simplex_optimal`](SimplexOptimal.lean)  
  When the identity size is a multiple of two to the power j, the simplex construction attains the lower bound for j plus one targets.
- [`RiffleLower.four_exact_of_two_ne_zero`](FourSymbols.lean)  
  The two-block rank on four symbols is exactly eight over every field in which two is nonzero.

## Sources and earlier formalizations

- Sarvesh Kapre. [Two-block riffle rank on 32 symbols](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/riffle-rank-lower-bound/paper.pdf). Formalizes.
- Benjamin Rossman. [Riffle Rank, Definition 3.1](https://users.cs.duke.edu/~br148/riffle-rank.pdf). Background.
- Mirandola, Zémor. [Overlapping-decoder reduction, Theorem 3.3](https://arxiv.org/abs/1501.06419). Background.
- [Related bounds](https://github.com/open-goat/pequalnp-proofs/discussions/26249). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/riffle-rank-lower-bound). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://github.com/sarveshkapre/pequalnp-proofs/tree/09f14ae39e894fbee892775dd9399b19c12df1f5/notes/riffle-rank-lower-bound). The six original proof modules match the archived fork by Git blob hash. This project combines the shortening, rectangular, simplex, square and four-symbol results.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
