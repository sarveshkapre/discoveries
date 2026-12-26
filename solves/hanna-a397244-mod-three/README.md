# The largest residue imbalance in a ternary block

[Paper](paper.pdf) · [BibTeX](citation.bib) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25665247) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.ternary-residue-imbalance-automaton) · [Paul D. Hanna, OEIS A397244](https://oeis.org/A397244)

The first block attains the maximum absolute imbalance at odd depths. At positive even depths the ninth block attains it.

Lean checks the aligned-block bound and its attainment. The deductions about arbitrary intervals are written arguments.

[Source](paper.tex) · [Aligned blocks and intervals](INTERVALS.md)

## The modulo-three generating series of OEIS A397244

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

## Exact residue counts

Let N(k) count nonzero residues for 0 ≤ n < 3^k. Then N(0), N(1), N(2)
are 1, 2, 4, and for every k ≥ 3,

    N(k) = 2 N(k−1) + 2 N(k−2) − 3.

Let D(k) count residue 1 minus residue 2 on the same interval. Its initial
values are 1, 2, 2, 5; its recurrence is
D(k+4) = 3 D(k+3) − 6 D(k+1) + 4 D(k). In particular for k ≥ 1,

    D(k) = 1 + 2^(k−1) − (2^(k/2−1) if k is even, otherwise 0).

The count of residue 1 or 2 is (N(k) ± D(k))/2, respectively.
To see the growth, write u(k)=N(k+1)−1. Then u(0)=1, u(1)=3 and
u(k+2)=2u(k+1)+2u(k). Its roots are 1±√3, and the positive-root
coefficient is 1/2+1/√3. Thus N(k) is asymptotic to a positive multiple
of (1+√3)^k; both nonzero residues have natural density zero, and residue
zero has density one. Indeed, any prefix length X between 3^k and
3^(k+1) has at most N(k+1) nonzero entries, which is o(X).
Along the complete ternary blocks the nonzero terms divide asymptotically
equally between residues 1 and 2 because 2<1+√3. The closed forms and
asymptotic deductions here are written consequences, not Lean theorems.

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
python3 count_replay.py
```

Lean 4.33.1 and pinned Mathlib checked the identity and
`HannaMod3.hanna_off_multiples`. These use only `propext`,
`Classical.choice` and `Quot.sound`. The Python checks are separate:
the ten-state calculator agrees with the reciprocal recurrence through
index 4,096 and with the directly solved defining diagonal through index
300. It also matches Hanna’s published terms through index 400. All 30 transitions are also derived in two ways. The ten-state table is also Lean-checked against the coefficients by
`HannaMod3.hanna_residue_by_digits`. The theorems `hanna_nonzeroCount`
and `hanna_signedCount` identify the word counts with actual coefficient
sums over each full ternary prefix. The affine and signed recurrences
are proved by propagation of finite vector identities, and the separate
Python replay checks the counts through all 19,683 coefficients of the
ninth prefix. The separate theorem `HannaMod3.hanna_ternary_111`
uses six series closed under digit sections (and their linear combinations).
Three successive digit-one sections annihilate them, and lower digits
preserve the simultaneous vanishing condition.

Hanna introduced the sequence and defining equation. See TrureTuring's
[separate parity result](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a397244-quadratic-power-diagonal-fibbinary-parity.html)
and [Rowland–Yassawi](https://arxiv.org/abs/1310.8635) for the general
Cartier automaton method.

## Aligned intervals

[Sharp discrepancy and replay instructions](INTERVALS.md) · [Lean source](HannaMod3Intervals.lean) · [Independent check](verify_intervals.py)

For the extension, run `lake build HannaMod3Intervals`. The arbitrary-interval deductions are outside this Lean check.
