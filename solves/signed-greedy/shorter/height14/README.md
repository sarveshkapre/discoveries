# How far do the finite exclusions go?

Every surviving sum-one rule in the following boxes has eventually periodic
gaps for the prescribed consecutive seed. Height means the largest absolute
coefficient. Both end coefficients must be nonzero. Interior zeros are allowed.

| Coefficients | Height at most | Rules | Excluded analytically | Period certificates |
|---:|---:|---:|---:|---:|
| 3 | 51 | 7,753 | 7,371 | 382 |
| 4 | 20 | 43,440 | 39,430 | 4,010 |
| 5 | 14 | 391,475 | 336,271 | 55,204 |
| Total | | 442,668 | 383,072 | 59,596 |

The boxes include the [earlier calculations](../README.md). The counts
cannot be added. They give no upper bound on the height of a hypothetical
shorter counterexample.

## Coverage

[coverage.py](coverage.py) enumerates every possible prefix and determines
the final coefficient by subtraction. With $t$ the absolute final coefficient
and $s_j$ the running sums through the antepenultimate coefficient, it uses
the following tests, in order.

* **Pivot.** At most one prefinal coefficient fails to be divisible by $t$.
  See [Residue.lean](../../lean/Residue.lean).
* **Parity.** The final coefficient has absolute value two.
  See [LastTwo.lean](../../lean/LastTwo.lean) and [the argument](../Last-two.md).
* **Forward.** The sum of $\max(-s_j,0)$ is less than $t$.
* **Backward.** The final coefficient is positive and the sum of
  $\max(s_j-1,0)$ is less than $t$.

The last two bounds are proved in [the distance argument](../../Barriers.md).
Only strict inequalities are used in the tables. These tests rule out
counterexamples. In particular, an excluded rule with final coefficient
one need not generate an infinite sequence.

Each remaining rule has exactly one row giving its length, coefficients in
order, number $n$ of terms through the first boundary and a positive period
$p$. A row certifies equality of the relevant states after $n$ and $n+p$
choices. It makes no minimality claim for either integer.

## Why the replay proves periodicity

The sum-one condition makes each trial translation invariant. At a boundary
it suffices to remember the preceding gaps used by the next expression, the
chosen points in reach of any backward query in the proposed block, and
outstanding marks to the right. If the two boundary states agree relative
to the last term, every failed trial and every accepted trial repeats after
translation. Induct on the trials within the block, then on the number of
blocks. Queries toward the past during a repeated block never go farther
back than the recorded reach, since the current term only moves forward.
A [longer explanation](../README.md#why-the-certificates-imply-periodicity)
gives the argument for the first implementation.

[replay.cpp](replay.cpp) uses the original linear forms and a circular buffer.
[verify_gaps.cpp](verify_gaps.cpp) independently works in gap coordinates
with prefix sums and a sliding window. The programs check the range they
need against a buffer bound of 32,768. The compiled programs used signed
integer overflow checks. There were 322,446,183,477 terms across all rows,
counting the seeds for each rule. The second program examined 567,632,519,293
trials. The largest backward reach, forward reach and accepted gap were
19,795, 28,613 and 2,202.

## Reproduce the checks

Use Python 3.9 or newer and a C++17 compiler with signed overflow sanitization.
Run the commands from this directory. Set `CXX` to a compiler path if needed.

```sh
python3 -IB verify.py
python3 -IB verify.py --full
```

The first command verifies the table digests, redoes the entire coverage
calculation, tests missing, duplicate and zero-period rows, and checks that
both programs reject a false period. It replays the eight shortest rows
per table. The second command repeats those integrity checks and replays
every row with both programs. Allow several hours for the full run.

[Coverage counts](coverage.log) and [full results](replay.log) record the
prior runs. The latter combines separate batches checked against the exact
rows. These finite computations are independent of the Lean theorems.
