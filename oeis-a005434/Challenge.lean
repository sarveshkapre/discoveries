module

public import Mathlib

@[expose] public section

-- Adapted for Lean modules. The parent statement is a proposition, with no proof assumed.

/-!
# A005434: Number of distinct autocorrelations of binary words of length n

Source: https://oeis.org/A005434
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Conjecture (OEIS): `a(n + 1) - a(n) < a(n + 13) - a(n + 12)` for all `n ≥ 1`.

## Encoding

* A binary word of length `n` is `w : Fin n → Bool`. Its autocorrelation is the set of its
  periods `p ∈ {0, …, n - 1}`: `p` is a period if `w j = w (j + p)` whenever `j + p < n`
  (so `0` is always a period). Recording it as a `Finset ℕ` loses nothing.
* `a n` is the number of distinct autocorrelations of binary words of length `n`.
-/

namespace OMA.S_oeis_a005434

/-- The autocorrelation (set of periods) of a binary word of length `n`. -/
def autocorrelation {n : ℕ} (w : Fin n → Bool) : Finset ℕ :=
  (Finset.range n).filter fun p => ∀ j : Fin n, ∀ h : (j : ℕ) + p < n, w j = w ⟨j + p, h⟩

/-- `a n`: the number of distinct autocorrelations of binary words of length `n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.image (fun w : Fin n → Bool => autocorrelation w)).card

abbrev RegistryClaim : Prop :=
    ∀ n : ℕ, 1 ≤ n → (a (n + 1) : ℤ) - a n < (a (n + 13) : ℤ) - a (n + 12)

end OMA.S_oeis_a005434

namespace OMA.R_oeis_a005434_R2

open OMA.S_oeis_a005434 (a)
open scoped Classical

/-- The period-set lift is injective and maps the stated fibers onto one another. In the two residue classes this determines the count exactly. -/
theorem residue_families :
  let signatures (n : ℕ) : Finset (Finset ℕ) :=
    Finset.univ.image (@OMA.S_oeis_a005434.autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) : ℕ :=
    (insert n (s.erase 0)).min' (by simp)
  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))
  let periodFiber (n p : ℕ) : Finset (Finset ℕ) :=
    (signatures n).filter fun s => basic n s = p
  (∀ (n p : ℕ), 0 < p → p < n → 2*p ≤ n+2 →
    periodFiber (n+p) p = (periodFiber n p).image (lifted p)) ∧
  (∀ p : ℕ, 0 < p → Function.Injective (lifted p)) ∧
  (∀ p j k : ℕ, 3 ≤ p → (j=1 ∨ j=2) → (periodFiber (p+(p-j)+k*p) p).card = a (p-j)) := by
  sorry

end OMA.R_oeis_a005434_R2
