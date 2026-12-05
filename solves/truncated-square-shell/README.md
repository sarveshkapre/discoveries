# A Lean replication of Huang’s 37-cell shell

A 20-cell connected shell encloses a connected hole of 37 cells in the truncated-square tiling. Peter Exley’s proposed formula for OEIS A394511 gives 22. Kolin Huang had already proved a rectangular family containing this witness and supplied an earlier Lean proof. This package is Sarvesh Kapre’s separate formal verification of the 37-cell case.

[Replication note](paper.pdf) · [LaTeX](paper.tex) · [Sarvesh’s Lean proof](Shell.lean) · [Coordinate checker](check_shell.py) · [OEIS problem](https://oeis.org/A394511) · [Huang’s written proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/oeis-A394511/COUNTEREXAMPLE.md) · [Huang’s Lean development](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/OeisA394511.lean)

## Reproduce the checks

From this directory, with elan and Python 3 installed, run

    lake exe cache get
    lake build Shell
    lake env leanchecker Shell
    python3 -I check_shell.py

Lean 4.33.1 and the pinned Mathlib revision check the connectivity of the hole, shell and entire infinite exterior. The endpoint declarations are Exley.counterexample and Exley.disproof. The witness gives an upper bound of 20 on the minimum at 37. Its exact value is undetermined by this calculation.

The Python checker constructs the hole from incidence with the 16 central octagons and recovers the shell by adjacency. It checks the resulting cell counts and connectivity, including three finite exterior windows.
