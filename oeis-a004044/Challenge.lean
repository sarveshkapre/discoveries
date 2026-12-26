module

public import Mathlib

@[expose] public section

-- Adapted for Lean modules. The parent statement is a proposition, with no proof assumed.

/-!
# A004044: The classic football pool problem: size of minimal covering code in {0,1,2}^n with
covering radius 1.

Source: https://oeis.org/A004044
Credit: @mbilenko03

Conjecture (Thomas Ordowski, Jul 10 2021): `a((3^m+1)/2) = 3^((3^m+1)/2 - m)` for `m > 0`.
(The entry adds the equivalent form `a((3^m-1)/2 + 1) = 3 * a((3^m-1)/2)`, using the known values
`a((3^m-1)/2) = 3^((3^m-1)/2 - m)` given by the ternary Hamming codes; the first form is stated.)

Conventions:
- Words of length `n` over `{0, 1, 2}` are functions `Fin n → Fin 3`, with the Hamming distance
  `hammingDist` (the number of coordinates where two words differ).
- A covering code with radius 1 is a set `C` of words such that every word is at Hamming distance
  at most 1 from some word of `C`. `a(n)` is the least size of such a code, written as an
  infimum over the attained sizes (the set is nonempty: all `3^n` words form a code).
- `(3^m + 1)/2` is exact natural-number division (`3^m` is odd).
-/

namespace OMA.S_oeis_a004044

/-- `C` is a ternary covering code of length `n` with covering radius 1. -/
def IsCoveringCode (n : ℕ) (C : Finset (Fin n → Fin 3)) : Prop :=
  ∀ x : Fin n → Fin 3, ∃ c ∈ C, hammingDist x c ≤ 1

/-- The minimal size of a ternary covering code of length `n` with radius 1 (OEIS A004044). -/
noncomputable def footballPool (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Fin n → Fin 3), C.card = k ∧ IsCoveringCode n C}

abbrev RegistryClaim : Prop := ∀ m : ℕ, 0 < m → footballPool ((3 ^ m + 1) / 2) = 3 ^ ((3 ^ m + 1) / 2 - m)

end OMA.S_oeis_a004044

namespace OMA.R_oeis_a004044_R2

/-- The smallest error fiber gives a lower bound for covers with centers in one fiber of a surjective homomorphism. -/
theorem surjective_slice {G B : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup B] [Fintype B] (f : G →+ B) (hf : Function.Surjective f)
    (C E : Finset G) (a : B) (same : ∀ c ∈ C, f c = a)
    (covers : ∀ x, ∃ c ∈ C, ∃ e ∈ E, c + e = x)
    {D : ℕ} (small : E.card < Fintype.card B * (D+1)) :
    Fintype.card G ≤ Fintype.card B * (C.card*D) := by
  sorry

/-- A ternary radius-one cover supported on an affine hyperplane has the conjectured lower bound for its size. -/
theorem affine_lower {s n : ℕ} (hlen : 2*n = 3^(s+1)+1) (hsn : s+1 ≤ n)
    (C : Finset (Fin n → ZMod 3)) (cover : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1)
    (f : (Fin n → ZMod 3) →+ ZMod 3) (hf : Function.Surjective f)
    (a : ZMod 3) (same : ∀ c ∈ C, f c = a) : 3^(n-(s+1)) ≤ C.card := by
  sorry

end OMA.R_oeis_a004044_R2
