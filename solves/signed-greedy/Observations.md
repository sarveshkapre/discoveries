# How many choices reveal the rule?

The six-coefficient example begins
$$
1,2,3,4,5,7,8,9,11,15,16,18,19,20,22,25,26,28,\ldots
$$
The last displayed number settles a natural question. Could the same
sequence come from a shorter sum-one rule?

**The answer is no, and 18 observations are sharp.** The five-coefficient
rule $(1,-8,18,-17,7)$ gives exactly the first 17 choices above. At the
next step it takes 29. The mark made at 25 already blocks 27, and the
mark made at 22 blocks 28. In contrast our six-coefficient rule skips
27 because its proposed mark is the earlier choice 26, then takes 28.

This minimum applies to *this sequence*. A [different family](examples/quint/README.md)
has unbounded gaps with five coefficients and the prescribed start.

## Each skipped integer supplies an equation

Write the coefficients as $(c_0,\ldots,c_{h-1},u)$ with sum one. Start
with $1,\ldots,h$. A choice must avoid the marks of earlier blocks. Its
own block must avoid marking the new choice or any earlier choice. For
a block beginning at index $i$, numbering from zero, a trial $x$ marks $v$
exactly when
$$
 x-v+\sum_{j<h} c_j(a_{i+j}-x)=0.
$$
Here $u=1-\sum_{j<h}c_j$, so only $h$ integers are unknown. We may even
allow $c_0=0$ for the lower bound.

For a concrete example suppose $h=4$. The skipped trial 6 can be
the mark made at 5. Otherwise its own mark must belong to
$\{1,2,3,4,5,6\}$. The first five choices are consecutive, so the
mark proposed at 6 exceeds the one made at 5 by exactly one. The latter
cannot lie among the choices. Thus it is either 6 or 0. This already
leaves just two equations.

For any skipped $x$ before $a_n$, try each earlier completed block
as a source of a mark equal to $x$, and each of $x,a_0,\ldots,a_{n-1}$
as a possible new mark. Every branch adds a linear equation. Drop the
branch if it forces a completed mark to equal any observed choice,
if it forces a nonzero constant to vanish, or if it violates integrality.
At each step we may pick any skipped integer since the observed list
fixes the block that preceded it. The finite trees for the lower bound
use only the first two kinds of contradiction.

For an example of a checkable branch, missing 6 because it was already
marked gives an equation on the coefficients. A later test can cancel one
coefficient by multiplying the two equations by the respective leading
coefficients and subtracting. Cancellation is performed only with a nonzero
pivot. The verifier works over the integers and loses no solutions.
For the integrality test, a common divisor of the variable coefficients
must also divide the constant.

## When does the choice list determine every coefficient?

For length five, assume the length is given. For the six-coefficient rule,
no length bound is needed. Any longer rule starts with 1 through 6,
but this sequence skips 6. The first row concerns the shorter rule that imitates the second.

| Length | Unique coefficient vector | Choices needed | Other rule matching one fewer | Next choices |
| --- | --- | ---: | --- | --- |
| 5 | $(1,-8,18,-17,7)$ | 16 | $(-5,10,10,-25,11)$ | 25 and 24 |
| 6 | $(-15,13,2,16,-12,-3)$ | 37 | $(58,-60,2,-57,61,-3)$ | 65 and 68 |

It takes fewer choices to rule out every shorter explanation than to
identify which six-term rule is running. The first jump of size 50 takes
place only at the 213th choice.

## Verification

* [ObservedTests.lean](lean/ObservedTests.lean) translates the chronological
  greedy definition into necessary equations. [AffineTests.lean](lean/AffineTests.lean)
  proves the elimination step.
* [Disjunction.lean](lean/Disjunction.lean) checks every allowed branch,
  including old marks, new marks, and self-hits. [FirstEighteen.lean](lean/FirstEighteen.lean)
  supplies the four refutations for lengths 2 through 5. [MinimumPrefix.lean](lean/MinimumPrefix.lean)
  verifies the finite observations and the sharp threshold for the length.
* [Recognition.lean](lean/Recognition.lean) contains the two identification
  certificates. [Identification.lean](lean/Identification.lean) gives the
  recovered vectors and verifies both alternatives. [AuditInference.lean](lean/AuditInference.lean)
  removes the length assumption for the six-term rule and rejects altered
  inputs and malformed certificates. The case trees come
  from [recovery_trees.py](lean/recovery_trees.py). The proofs use kernel
  computation and do not rely on Python's correctness.
