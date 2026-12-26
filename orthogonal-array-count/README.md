# Odd-index orthogonal arrays and a recurrence on strength parameters

For strength two, four columns and odd index at least three, actual isomorphism classes have the displayed count by colored partitions. Separate marked-gap and sign identities give a recurrence on the weight parameters.

## Scope

The higher-strength interpretation uses the written classification argument. The four-column count previously had a proof by julianibarz. Colin Barker gave an empirical series and Sean A. Irvine stated the partial-sum conjecture.

## Compared declarations

- [`A130145.arrays_count`](A130145Classification.lean)  
  For odd index at least three, the number of isomorphism classes of four-column strength-two arrays is the indicated sum of colored partition counts.
- [`StrengthPair.signWeight`](StrengthPair.lean)  
  The sign bijection turns the signed contribution and last gap into two nonnegative part weights.
- [`StrengthPair.countStep`](StrengthPair.lean)  
  Under the stated finiteness conditions the free weight count splits into a marked count and a lower-weight free count.
- [`StrengthPair.markedWeight`](MarkedGaps.lean)  
  The marked gap changes weight by twice its position.

## Sources and earlier formalizations

- Sarvesh Kapre. [Binary orthogonal arrays at consecutive strengths](https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/paper.pdf). Formalizes.
- [OEIS A130145](https://oeis.org/A130145). Background.
- John Stufken, Boxin Tang. [Classification of binary orthogonal arrays](https://doi.org/10.1214/009053606000001325). Background.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count). Public proof sources adapted to the module system for Lean 4.36.0. The original statements are listed separately.
- [Earlier Lean work](https://github.com/lefttosolve2/open-math-agents/pull/51035). Earlier formal proof of the four-column special case by julianibarz. This project includes a different proof and the marked parameter recurrence.

## Authorship and checks

Sarvesh Kapre directed the investigation. OpenAI Codex assisted with the mathematical work, formalization and preparation of this Lean port. Upstream contributions are identified separately. Historical model versions and inference costs are not asserted.

The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake exe cache get
lake build
```
