# Lean check for the second exception

The first exception after the fifth term occurs at 58. The value is 533792964192497. This directory formalizes the argument in two parts so that the cost and the trust boundary are visible.

1. [Reduction.lean](Reduction.lean) proves that a specific Boolean equality implies the exact counterexample. The Lean kernel checks this implication, the infinite tail and every lower witness with only the standard axioms. The hypothesis is `StrictFactorial.cover 24 0 0 = true`.
2. [FiniteCheck.lean](FiniteCheck.lean) establishes that equality by `native_decide`. This step trusts Lean's compiler. [Result.lean](Result.lean) uses it to prove the complete statement. This build does **not** meet the kernel-only requirement for a Left to Solve proof. The separate [integer verifier](../check.cpp) runs without Lean.

## Replay

Use Lean 4.33.1 with the Mathlib revision in [lakefile.toml](lakefile.toml). On macOS or Linux, run from this directory with Elan and the Lean toolchain installed.

~~~sh
lake exe cache get
sh reproduce.sh reduction
sh replay-kernel.sh
sh reproduce.sh full
~~~

The reduction stops at the implication. The middle script replays those six modules with Lean’s standalone checker. The full run compiles the pure Lean checker from [Blocks.lean](Blocks.lean) into a local shared library using the toolchain's C compiler, invokes the finite check and prints the axioms used by the conclusions. The finite computation alone took about 25 minutes on the first macOS run. Times depend on the machine. No prebuilt evidence or external decision procedure is imported. The axiom report for the finished result includes a generated axiom under `StrictFactorial.finiteCheck` with `native_decide` in its name. The compiler-independent files do not depend on that axiom. The proof package contains no unfinished declarations.

## What to check

- [The recurrence](OMAStatements/S_oeis_a218976_c2.lean) retains the three definitions from [the corrected statement](https://github.com/lefttosolve2/open-math-agents/blob/5b9a76484796978e6ec201a5390b40427b4f9b44/statements/oeis-a218976-c2.lean). The original conjecture declaration is omitted. The conclusion of `StrictFactorial.disproof` negates the exact statement. The implication from the finite check was also tested directly against the original declaration with Lean’s `type_of%` notation.
- [Arithmetic.lean](Arithmetic.lean) relates factorial divisibility to base-five digit sums, bounds the infinite tail and proves that the divisibility by four allows a strict inequality with three spare units.
- [Soundness.lean](Soundness.lean) proves that a successful scan covers a whole base-five interval. It replaces individual slope bounds by exact constants where a floor stays fixed. It tracks the penalty from changing the endpoint using the low digits. This more precise check uses scale $2^{62}$ and slope gap $25829$. The simpler C++ check uses $2^{65}$ and $206850$.
- [Greedy.lean](Greedy.lean) uses the same witnesses as [the table](../witnesses.txt). The step from 241 to 242 uses the strict inequality. Every other step has a positive witness against the previous integer.
- [Result.lean](Result.lean) proves `StrictFactorial.first_additional_exception` and `StrictFactorial.disproof`. Only the call through `StrictFactorial.finiteCheck` needs compiler trust.

## Credit and scope

Sunidhi Ashtekar and Sarvesh Kapre jointly directed the work. OpenAI Codex developed and checked this formalization. The recurrence is from GuillaumeBAUD-coder. The arithmetic and selected proof steps adapt [ryamauchi's proof for the version allowing repetitions](https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean). The Lean files are distributed under the [Apache License 2.0](LICENSE) with the [upstream notices](NOTICE). See the [main result](../README.md) for the mathematical source and priority comparison.
