# Optimal Weak Privacy for Quadratic Zero-Sum Sharing over Square Alphabets

These are the ancillary files for the nine-page paper by Sarvesh Kapre. Start with the [printed Lean statements](verification/Inspect.txt) or the [nine-symbol check](verification/grids.txt). All commands below run from the `anc` directory. The paper is self-contained.

## What is verified

Each share is a point of a plane over a field of size \(r\). The dealer is uniform on zero-sum rows of the requested sign. In `WeakPrivacy.Square` the parameter `k` counts observed seats, so the population is `k + 2`. In `exact_optimum` the names `p` and `n` refer to the prime and extension degree, written \(\ell\) and \(d\) in the paper. The privacy parameter belongs to the real set `attainable`.

| Location | Declarations and hypotheses |
|---|---|
| Sections 2–3 | [Model](proof/Model.lean) and [Dealer](proof/Dealer.lean) define the row law, normalization and events. `secure_iff` relates the full scheme to pointwise inequalities. Extra coordinates can be ignored in an event. |
| Theorem 1 | In [Exact](proof/Exact.lean), `exact_optimum` allows a different planar map and test for each population. It gives the greatest uniform ratio. In `fixed_dealer` the map and test are chosen before the population size. |
| Section 4 | [Plane](proof/Plane.lean), [Rank](proof/Rank.lean) and [Sufficient](proof/Sufficient.lean) check the construction, the characteristic-dependent mean and the strict finite inequalities. |
| Sections 5–6 | [Mix](proof/Mix.lean) proves `table_limit` by energy contraction. [Limit](proof/Limit.lean) gives `eventually_visible` and `limit_cap`. [Moments](proof/Moments.lean), [Sharp](proof/Sharp.lean) and [Optimum](proof/Optimum.lean) supply the moment, parity and upper bound. |
| Theorem 4 | [Equality](proof/Equality.lean), [Multiplier](proof/Multiplier.lean) and [Classification](proof/Classification.lean) prove `classify` for the majority-positive labeling. It requires `QuadraticOver` over the prime field. The integer translation equation is for \(g=rf-1\). |
| Consequences | [Corollaries](proof/Corollaries.lean) contains `forced_split` and `finite_improvement`. The latter uses the scaled equation, provided by the construction or by `all_scalars`. [Readout](proof/Readout.lean) specializes the value at 9 and 81 symbols. |

The converse assumes `Planar`, which requires the parallelogram identity, \(F(0)=0\), bijective doubling and bijective nonzero differences. The homogeneous planar quadratics in the paper satisfy these hypotheses. The result does not compare all anonymous distributions.

The convergence theorem in Lean concerns the table mean. The limit of the best privacy ratios for the witness follows on page 4 from the all-zero observation and the proved lower guarantee. The four-share mixing proof, the matrix diagonalization and the six-grid argument are written arguments. In particular, the enumeration is separate from the Lean evidence.

## Quick checks

Use Python 3.10 or later with its standard library. The two enumerations require assertions to be enabled.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -IB proof/replay.py --integrity-only
python3 -IB verification/grids.py
python3 -IB verification/audit.py
```

Compare the outputs with [grids.txt](verification/grids.txt) and [counts.txt](verification/counts.txt). The first filters all four-share rows by the zero-sum constraint, checks the figures and examines every nonconstant sign rule up to label exchange for ordinary squaring on nine symbols. The second computes the last share directly, includes larger alphabets and a second map, and counts 3,522,346 row visits including repetitions. Neither enumeration proves a claim for unbounded populations.

## Full replay

The [manifest](proof/manifest.json) records Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the 16 module hashes and 36 named declarations. Supply the matching Lean toolchain and a prebuilt Mathlib tree with its dependencies. The runner checks the Lean version and source hashes. The caller verifies the Mathlib build. Binaries, Mathlib and caches are external prerequisites.

```sh
python3 -IBu proof/replay.py --toolchain "$LEAN_TOOLCHAIN_DIR" --mathlib "$MATHLIB_DIR" --nanoda
```

The runner uses a temporary directory and the included macOS network-denying sandbox. On another system use `--isolated-host` only in an already isolated offline environment without credentials. The optional second kernel requires `leanexport` and `nanoda_bin` in the toolchain's `bin` directory. Omit `--nanoda` to compile, replay with Lean's kernel and run the statement checks alone.

The separate caller [Inspect.lean](verification/Inspect.lean) imports the compiled development, checks the impossibility of 41/100 uniformly at nine symbols and compares the printed statements against [Inspect.txt](verification/Inspect.txt). It is outside the 16 proof modules. The [recorded replay](verification/replay.txt) includes an initial local dependency-cache check and records the tool versions and checker digests. The only axioms reported for the 36 named declarations are `propext`, `Classical.choice` and `Quot.sound`. Nanoda independently checked 28,008 declarations in their dependency closure.
