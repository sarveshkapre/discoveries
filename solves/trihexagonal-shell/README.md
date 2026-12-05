# A 23-tile shell enclosing 31 tiles

Counterexample · Lean counterexample

## Exley’s 23-cell trihexagonal boundary

**Question.** Can a connected 23-tile shell on the trihexagonal tiling enclose at most 29 tiles?

**Result.** A connected shell of 23 tiles encloses 31. A Lean certificate checks the tile counts and connectivity of the shell, hole and exterior. The optimum remains undetermined.

[Original conjecture](<https://oeis.org/A395802>) · [Claim record](../../catalog/records/a395802-trihexagonal-shell.md)

## Attribution and scope

Peter Exley posed the capacity question in OEIS A395802. The construction refutes the proposed formula at shell size 23. It leaves the largest achievable hole at that size undetermined.

## Witness and replay

[Tiling diagram](enclosure.svg) · [Lean certificate](Shell.lean) · [Published source](https://sarveshkapre.com/research/trihexagonal-shell/Shell.lean)

The certificate establishes a connected hole, a connected shell, and connectivity of the entire exterior. Its final declaration is `ExleyTrihexagonal.disproof`. Use a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1. From this package directory run the following command.

```sh
lake +leanprover/lean4:v4.33.1 -d "$mathlib_root" env lean "$PWD/Shell.lean"
```

[Verification record](verification.md) · [Machine-readable provenance](source.json)
