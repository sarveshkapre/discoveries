# Prescribing the block minima of strongly monotone partitions

A deletion bijection gives a weighted recurrence for each prescribed set of block minima. Encoding the minima as a binary mask identifies the auxiliary sequence and gives the total count for A092920.

## Scope

Mikhail Kurkov proposed the formula. Kolin Huang proved the total count by generating functions and continued fractions. The additional structural claim here is at fixed block minima.

## Compared declarations

- [`KurkovA092920.card_partition_split`](PartitionSplit.lean)  
  Splitting off the rightmost prescribed block gives a binomial transform of counts for the padded mask.
- [`KurkovA092920.binCount_eq_aux`](BinaryMasks.lean)  
  Within the stated size range the number of partitions of a mask depends only on its binary value.
- [`KurkovA092920.aux_recurrence`](BinaryMasks.lean)  
  The mask counts satisfy the recurrence proposed by Kurkov.
- [`KurkovA092920.a092920`](MaskCount.lean)  
  The auxiliary sequence is unique and its partial sums count strongly monotone set partitions.

## Sources and earlier formalizations

- Sarvesh Kapre. [Block-minimum masks for strongly monotone set partitions](https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/strongly-monotone-partition-masks/paper.pdf). Formalizes.
- Mikhail Kurkov. [OEIS A092920](https://oeis.org/A092920). Background.
- Kolin Huang. [Earlier proof for the total count](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A092920/PROOF.md). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/09637739d44317d8a3f5797ea71a13477390cbf6/solves/strongly-monotone-partition-masks). Public proof sources adapted to the module system for Lean 4.36.0. The original statements are listed separately.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
