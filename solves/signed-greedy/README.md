# Unbounded gaps in greedy sequences avoiding linear expressions

Sarvesh Kapre · Independent Researcher · 28 December 2026 · Proofs and computation

Start with 1, 2, 3, 4, 5. Choose each subsequent integer as small as possible so that no value of the linear expression on six consecutive terms is itself a term. With coefficients **(−15, 13, 2, 16, −12, −3)**, the gap from 450 to 500 leads to one from 1248 to 1498. Each time the mechanism returns, the gap is five times larger. The sequence continues forever. Its gaps cannot be eventually periodic.

Read the [proof with all trial tables](checks/Counterexample.md), the [argument for the positive results](https://sarveshkapre.com/research/greedy-rules/) and the [source and priority notes](Sources.md). The earlier explanation covers the special cases. The six-coefficient example here resolves the unrestricted question. The problem numbers below refer to [Thanh, v2.1](https://zenodo.org/records/25410610). The findings await independent mathematical review. OpenAI Codex developed arguments, code and text under Sarvesh Kapre's direction.

## What the files prove

* **1.20 is false.** [Rule.lean](lean/Rule.lean) enforces the three chronological tests and the smallest allowed choice from the start. [Six.lean](lean/Six.lean) defines the six coefficients. [SeedBridge.lean](lean/SeedBridge.lean) derives the initial state through 500 from this rule. The proof follows the state through [entry](lean/Enter.lean), [repetition](lean/Middle.lean), [interruption](lean/ExitSix.lean) and [the jump](lean/Jump.lean).
* [Counterexample.lean](lean/Counterexample.lean) proves the exact jumps, existence, unboundedness and failure of eventual periodicity. Look for `SignedGreedy.Six.counterexample` and `SignedGreedy.Six.conjecture120_false`. For each integer $j\ge 0$ the term at one-based index $N=213+375(5^j-1)/4+4j$ equals $250\cdot5^j+250-2j$ and its incoming gap is $50\cdot5^j$. Lean uses index $N-1$ for that term.
* **Density.** [DensityInterval.lean](lean/DensityInterval.lean) proves that the complete set of limit points of the counting ratio is $[3/8,15/32]$. See `SignedGreedy.Six.density_interval` and the [written argument](checks/Counterexample.md#density).
* **6.11 is true.** [Dyadic.lean](lean/Dyadic.lean) proves the conjectured word from the first gap, its least positive period, length and span for every $e=k+2$, $k\ge0$. See `SignedGreedy.Dyadic.survives` and `SignedGreedy.Dyadic.conjecture611`.
* The positive results include [bounded gaps for sums at least two](lean/Bounded.lean) (1.17) and [the divisibility condition for periodic gaps](lean/Residue.lean). The [earlier note](https://sarveshkapre.com/research/greedy-rules/#gaps) explains the stopping test and the implication for 1.18 via Thanh's Theorem 1.9. Those last two arguments are in prose.

## Could five coefficients suffice?

* **For this sequence, six are necessary.** The [first 18 terms](Observations.md) determine the length among sum-one rules with the prescribed seed. The first 37 determine all the coefficients. Both thresholds are sharp. [AuditInference.lean](lean/AuditInference.lean) gives the precise statements.
* **For an arbitrary example, the minimum is still between three and six.** [The finite exclusions](shorter/height14/README.md) cover 442,668 rules, including every five-coefficient rule of height at most 14. [Distance bounds](Barriers.md) exclude other infinite families. The [changed-seed example](shorter/One-unit-change.md) uses a different initial condition.
* **Waiting for a cycle can be misleading.** The five coefficients (63, −63, −67, 71, −3) give a gap of 3,306,568,082. The gap sequence first becomes periodic after exactly 6,923,127,393 gaps. [A residue test](examples/five/SingleFive.md) explains the example. For every fixed power of the height, some eventually periodic rules in this family exceed that power in both gap size and least preperiod. See [FiveGrowth.lean](lean/FiveGrowth.lean) and [AuditFive.lean](lean/AuditFive.lean). No fixed member with unbounded gaps is known from this test.

## Replay

Run in a fresh copy. The source list, pinned release and mathlib revision are in [replay.sh](lean/replay.sh), [lean-toolchain](lean/lean-toolchain) and [mathlib-revision](lean/mathlib-revision). Use Lean 4.33.1 with leanchecker and an already built mathlib checkout at the recorded revision.

```sh
shasum -a 256 -c SHA256SUMS
M=/absolute/path/to/mathlib4 bash lean/replay.sh
```

The alternative flat-cache route used for the fresh replay is `FLAT_CACHE=/absolute/path/to/cache bash lean/replay.sh`. It reads the mathlib revision from the cache’s Lake manifest and uses the compiled directories under `packages/`. Use one cache layout at a time.

All 75 modules compiled with warnings treated as errors and passed kernel replay. The [fresh replay](lean/fresh-replay.txt) rebuilt all 75 from sources using the pinned dependencies in a flat local cache. For the original 35 modules, the [initial log](lean/verification.txt) covers 33 modules and the [density log](lean/density-verification.txt) covers the remaining two. The audit files print theorem statements and axiom dependencies and test deliberately incorrect values. The theorem audits list only standard Lean axioms. Neither Python nor C++ is an input to the Lean proof.

Use Python 3.9 or newer with assertions enabled and a C++17 compiler supporting signed overflow checks for the separate computations. The direct five-coefficient scan uses about 104 MB. The first two Python programs are independent arithmetic checks of the six-coefficient construction. The short and long five-coefficient computations are described in [the five-term example](examples/five/five.md). The earlier certificate script intentionally prints a rejected example. The last command below checks the larger tables and replays a short sample with both programs. The [full replay](shorter/height14/README.md#reproduce-the-checks) takes much longer.

```sh
python3 -B checks/check_counterexample.py
python3 -B checks/verify_counterexample.py
python3 -B examples/five/jump.py
c++ -std=c++17 -O3 examples/five/check_five.cpp -o check_five
./check_five
python3 -B shorter/one_unit.py
python3 -B shorter/check_two.py
sh shorter/verify.sh
python3 -IB examples/five/single_five.py
python3 -IB shorter/height14/verify.py
```

The [package metadata](source.json) records the theorem names, upstream edition, software versions and Lean source blob IDs. Dependencies remain at their original sources.
