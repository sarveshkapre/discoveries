# Exact thresholds for round-by-round soundness under parallel repetition

How many independent copies of a two-round proof are needed to reduce the round-by-round error from 1/8 to 1/512? Six copies can still have error 389/131072. Seven copies suffice and attain 1/512 in the sharp example. The [four-page research draft](paper.pdf) gives the exact threshold for a sequence of round bounds. This archived PDF is byte-identical to the [December public attachment](https://github.com/user-attachments/files/35855433/repetition.pdf). [TeX source](paper.tex) · [initial result](../../catalog/records/crypto-0077.md) · [general threshold](../../catalog/records/crypto-0077-general-threshold.md)

## Proof and scope

The verifier draws a fresh challenge independently in each copy. The prover may correlate its messages across copies. The verifier accepts when every copy accepts. Working backward from the last round, the threshold is the least number of copies such that the probability of too few surviving copies in a binomial experiment stays within the error target.

[GeneralUpperBound.lean](GeneralUpperBound.lean) proves the universal upper bound and joins it to the necessity argument in [GeneralLowerBound.lean](GeneralLowerBound.lean). The final equivalence is `FlagRepetition.Parallel.universal_budget_iff`. Its specialization `FlagRepetition.Parallel.eight_symbol_budget` proves that at least seven copies are necessary and sufficient in the two-round example. The lower-bound witness uses exactly sampled flags. If the model imposes ordinary false-acceptance probability at most 1/3 as well, the witness must meet that requirement. In the example its ordinary base error is 15/64.

[SevenCopies.lean](SevenCopies.lean) checks the small exact bounds. The general criterion for when precisely the proposed copy count suffices and the classical finite-field sum-check specialization have written proofs in the draft. [The Python checker](verify.py) reproduces both small errors and tests finite instances of those two arguments. [Verification results](verification.txt)

## Credit and review

Sarvesh Kapre directed the investigation. OpenAI Codex developed the example, recurrence and checks for the [November submission](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294) and assisted with the manuscript. Aries Yuangga’s group independently obtained the example and recurrence. They proposed the exact-copy criterion and the classical sum-check specialization. The public draft and subsequent invitation to collaborate preserve that attribution. [Independent contribution](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294#issuecomment-7334105105) · [Public draft and invitation](https://github.com/crypto-conjura/crypto-conjura.github.io/pull/294#issuecomment-7405088259)

## Replay

With the pinned toolchain installed, run these commands in this directory.

```sh
lake exe cache get
lake build
for module in GeneralLowerBound GeneralUpperBound SevenCopies; do
  lake env leanchecker -v "$module" || exit 1
done
python3 -IB verify.py
```
