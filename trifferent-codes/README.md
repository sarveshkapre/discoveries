# Two constructions of trifferent codes

Every three distinct words of a trifferent code show all three symbols at some common coordinate. An ordered construction gives 10t words of length 4t + 2 for positive t. A separate length-ten code has 30 words.

## Scope

The ordered construction is due to N. N. Amarnani. The targets give constructions and padding, with no upper bound or claim that the 30-word example is optimal or first.

## Compared declarations

- [`Trifferent30.exists_thirty_words_length_ten`](Code30.lean)  
  Thirty distinct length-ten ternary words are trifferent.
- [`ThetaFamily.certified_family`](ThetaFamily_Verified.lean)  
  There are 10t such rows at length 4t+2.
- [`ThetaFamily.certified_all_lengths`](ThetaFamily_Verified.lean)  
  Padding yields a family at every length at least six.

## Sources and earlier formalizations

- Sarvesh Kapre. [Two certificates for trifferent codes](https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/trifferent-codes/paper.pdf). Formalizes.
- N. N. Amarnani. [Bounds on Trifferent Codes, section 6.1](https://repository.tudelft.nl/record/uuid:57a405cf-c3f2-4aa2-afd0-7c2840a9c8b6). Formalizes.
- [Earlier Lean work](https://github.com/sarveshkapre/discoveries/tree/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/solves/trifferent-codes). Source development for this port. The Challenge extracts its definitions and theorem signatures, and the Solution imports the adapted proofs.
- [Earlier Lean work](https://doi.org/10.5281/zenodo.25146878). Archived release of the earlier development. This registry edition uses Lean 4.36.0 and separate statement and proof modules.

## Authorship and checks

Sarvesh Kapre directed the study and reports reviewing the full mathematical argument. OpenAI Codex developed arguments, wrote Lean proofs and assisted with writing and porting. Earlier work is cited separately.

The author reports following and reviewing the mathematical argument. The agent compared the formal targets against the source development and prepared separate statements. This account does not claim anonymous peer review, independent expert endorsement or priority.

The project uses Lean 4.36.0. [Challenge](Challenge.lean) states the targets independently. Its deliberate proof holes mark exactly the declarations to be compared. [Solution](Solution.lean) imports their complete proofs and prints their axioms. The allowed axioms are propositional extensionality, classical choice and quotient soundness. A successful Lake build alone does not establish equivalence. The registry runs Comparator using [the configuration](comparator.json).

From this project directory, run the following commands.

```sh
lake build
```
