import PackedCertificate

namespace OMA.Lozenge

open Finset

noncomputable def difference (k order n : ℕ) : ℤ :=
  ∑ s ∈ range (order+1), ((-1 : ℤ)^s * (order.choose s : ℤ) * (tilings (n-s) k : ℤ))

def sextupleFactorial (k : ℕ) : ℤ := ∏ j ∈ range k, (6 * (j : ℤ) + 3)

def NominalDomain (k order n : ℕ) : Prop :=
  ∀ s < order + 1, k ≤ (n-s)*(n-s+1)/2

def ConjectureEven : Prop :=
  ∀ k n : ℕ, 2*k+1 ≤ n → NominalDomain k (2*k) n → difference k (2*k) n = sextupleFactorial k

def weight (order s : ℕ) : ZMod 3 := (-1 : ZMod 3)^s * (order.choose s : ZMod 3)

theorem difference_mod (order n : ℕ) :
    (difference 9 order n : ZMod 3) =
      ∑ s ∈ range (order+1), (weight order s * (rotationCount (n-s) : ZMod 3)) := by
  simp only [difference, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply sum_congr rfl
  intro s _
  unfold weight
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (tilings_modEq_rotationCount (n-s))]

def stencil18 : Finset ℕ := {0,9,18}

theorem stencil18_subset : stencil18 ⊆ range 19 := by decide

theorem weight18_out (s : ℕ) (hs : s ∈ range 19) (h : s ∉ stencil18) : weight 18 s = 0 := by
  rw [mem_range] at hs
  interval_cases s <;> first | exact False.elim (h (by decide)) | decide

theorem checkEven_mod (checked4 : rotationCount 4 = 0) (checked13 : rotationCount 13 = 62917) (checked22 : rotationCount 22 = 1902706) : (difference 9 18 22 : ZMod 3) = 2 := by
  rw [difference_mod]
  have h := sum_subset stencil18_subset (f := fun s => weight 18 s * (rotationCount (22-s) : ZMod 3)) (by
    intro s hs ho
    rw [weight18_out s hs ho, zero_mul])
  rw [← h]
  simp only [stencil18, sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, sum_singleton, Nat.reduceSub]
  rw [checked4, checked13, checked22]
  decide

theorem checkEven (checked4 : rotationCount 4 = 0) (checked13 : rotationCount 13 = 62917) (checked22 : rotationCount 22 = 1902706) : difference 9 18 22 ≠ sextupleFactorial 9 := by
  intro h
  have hc := checkEven_mod checked4 checked13 checked22
  rw [h] at hc
  exact (show (sextupleFactorial 9 : ZMod 3) ≠ 2 by decide) hc

end OMA.Lozenge
