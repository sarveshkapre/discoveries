# The modulo-three generating series of OEIS A397244

For Paul D. Hanna's [A397244](https://oeis.org/A397244), write `C` for the
ordinary generating series reduced modulo three. Then

```text
C(x) = 1 + x + x³ / C(x³).
```

In particular, if `n > 1` and `3` does not divide `n`, then `a(n) ≡ 0 (mod 3)`.
The identity determines all residues: each new coefficient uses only earlier
ones through the reciprocal. This is not the separate parity conjecture in
the OEIS entry, and no claim of priority is made.

If an index contains `111` in base three, its coefficient is also divisible
by three. More precisely, for any `k, m ≥ 0` and `0 ≤ lo < 3^k`, the index
`lo + 3^k (13 + 27m)` has zero residue. Taking `m = 0` gives a run of
`3^k` consecutive multiples of three starting at index `13 · 3^k`.

## Proof and replay

[HannaMod3.lean](HannaMod3.lean) proves `HannaMod3.hanna_mod_three` from the
normalization `a(0)=a(1)=1` and the integer diagonal in formula (1). It
constructs a reciprocal by iterating `D ↦ 1 − xD − x³D⁴`. For
`G = 1+xD` and `C = x+G(x³)`, one has `CD=1`. The coefficients
`H(m) = [x^m]G C^(2m)` vanish for all positive `m`: the residue sections
give `H(3j+1) = H(3j+2) = 0` and `H(3j) = H(j)` for `j > 0`.
The three index classes then verify the diagonal for `C`. Its unit
multiplier on the next coefficient gives uniqueness modulo three.

```sh
lake exe cache get Mathlib.RingTheory.PowerSeries.Expand Mathlib.FieldTheory.Finite.Basic Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination
lake build
python3 -I verify_a397244.py
python3 independent.py
```

Lean 4.33.1 and pinned Mathlib checked the identity and
`HannaMod3.hanna_off_multiples`. These use only `propext`,
`Classical.choice` and `Quot.sound`. The Python checks are separate:
the ten-state calculator agrees with the reciprocal recurrence through
index 4,096 and with the directly solved defining diagonal through index
300. It also matches Hanna’s published terms through index 400. All 30 transitions are also derived in two ways. The table itself
is not formalized in Lean. The separate theorem `HannaMod3.hanna_ternary_111`
uses six series closed under digit sections (and their linear combinations).
Three successive digit-one sections annihilate them, and lower digits
preserve the simultaneous vanishing condition.

Hanna introduced the sequence and defining equation. See TrureTuring's
[separate parity result](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a397244-quadratic-power-diagonal-fibbinary-parity.html)
and [Rowland–Yassawi](https://arxiv.org/abs/1310.8635) for the general
Cartier automaton method.
