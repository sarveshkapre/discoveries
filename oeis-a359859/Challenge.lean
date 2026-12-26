module

public import Mathlib

@[expose] public section

-- Statement adapted from https://github.com/sarveshkapre/discoveries/blob/a3c1ae76ca79cbb7a7d11ca54f7ce9653e7175e4/community/left-to-solve/49436/oeis-a359859.lean
-- The target is represented by the explicit proposition RegistryClaim.

/-!
# Circles on a two-row square grid

Source: https://oeis.org/A359859 (Scott R. Shannon, 2023).

The count in the conjecture concerns distinct circles, represented by their
center and squared radius. The two Boolean values encode the two grid rows.
-/

namespace OMA.S_oeis_a359859

abbrev Center (n : ℕ) := Bool × Fin n

def horizontal {n : ℕ} (i j : Fin n) : ℕ :=
  (i.val - j.val) + (j.val - i.val)

def squaredRadius {n : ℕ} (c p : Center n) : ℕ :=
  horizontal c.2 p.2 ^ 2 + if c.1 = p.1 then 0 else 1

def centerRadii {n : ℕ} (c : Center n) : Finset ℕ :=
  ((Finset.univ : Finset (Center n)).erase c).image (squaredRadius c)

def circles (n : ℕ) : Finset (Σ _ : Center n, ℕ) :=
  Finset.univ.sigma centerRadii

def a001859 (n : ℕ) : ℕ := n * (n + 1) / 2 + (n + 1)^2 / 4

/-- The formula as stated, at the positive indices of OEIS A359859. -/
def Conjecture : Prop := ∀ n : ℕ, 0 < n → (circles n).card = 4 * a001859 (n - 1)

abbrev RegistryClaim : Prop := Conjecture

end OMA.S_oeis_a359859

/-- The formula as stated for all positive widths fails at one column. -/
theorem OMA.disproof : ¬ OMA.S_oeis_a359859.RegistryClaim := by
  sorry

namespace Shannon

open OMA.S_oeis_a359859

/-- From width two onward the quadruple formula for the circle count is correct. -/
theorem corrected (n : ℕ) (hn : 2 ≤ n) : (circles n).card = 4 * a001859 (n-1) := by
  sorry

/-- With just one column there are precisely two circles. -/
theorem single_column : (circles 1).card = 2 := by
  sorry

end Shannon
