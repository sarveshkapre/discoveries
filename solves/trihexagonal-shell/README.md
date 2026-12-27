# A 23-tile shell enclosing 31 tiles

**Literature update.** Triviality exhibited 23 around 31 on September 20. Kapre’s November 28 record documents a Lean check of this size. On November 29, yiliya6 gave the family 12k − 1 around 9k² − 3k + 1. Setting k = r + 1 gives the December 5 paper’s family. Yiran Xu’s later minimum formula proves 31 optimal. [Comparison and sources](../../PRIORITY.md#a395802-trihexagonal-shell)

Counterexample · [Research note (PDF)](paper.pdf) · [LaTeX](paper.tex)

## Exley’s 23-cell trihexagonal boundary

**Question.** Can a connected 23-tile shell on the trihexagonal tiling enclose at most 29 tiles?

**Result.** A connected shell of 23 tiles encloses 31. A Lean certificate checks the tile counts and connectivity of the shell, hole and exterior.

[Original conjecture](<https://oeis.org/A395802>) · [Claim record](../../catalog/records/a395802-trihexagonal-shell.md)

## Attribution and scope

Peter Exley posed the capacity question in OEIS A395802. The construction refutes the proposed formula at shell size 23. The certificate checks feasibility. Xu’s separate result gives the upper bound.

## Witness and replay

[Tiling diagram](enclosure.svg) · [Lean certificate](Shell.lean) · [Published source](https://sarveshkapre.com/research/trihexagonal-shell/Shell.lean)

The certificate establishes a connected hole, a connected shell, and connectivity of the entire exterior. Its final declaration is `ExleyTrihexagonal.disproof`. The package pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In this directory run

```sh
lake exe cache get
lake build
lake env leanchecker Shell
python3 check_shell.py
```

The Python check reconstructs the radius-one coordinates and the omitted triangle from the Lean witness. For radii one through twelve it checks the counts, separation, connectivity of the hole and shell, and connectivity of a larger exterior patch.

## The radius family

The [paper](paper.pdf) proves that a shell of size 12r + 11 can enclose 9r² + 15r + 7 cells for every integer r ≥ 1. The shell-to-square-root-of-area ratio tends to 4, which rules out the proposed asymptotic constant √18 for the minimum shell size. This family has a written proof. The Lean certificate proves the concrete case r = 1.

[Verification record](verification.md) · [Machine-readable provenance](source.json)
