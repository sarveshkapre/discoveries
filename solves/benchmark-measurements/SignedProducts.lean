import Mathlib.Tactic

/-! Local sign identification and a discrete upper bound for all dimensions. -/
namespace SignedProducts
noncomputable section
open Finset
theorem signs_coincide {K : Type} [Field K] (ho : (2 : K) ≠ 0) (a b : K) :
    a+b = a-b ↔ b=0 := by
  constructor
  · intro h
    have he : 2*b = 0 := by linear_combination h
    exact (mul_eq_zero.mp he).resolve_left ho
  · intro h
    simp [h]

def p (k : ℕ) : ℝ := ((2*k).choose k : ℝ) / 4^k
theorem ratio (k : ℕ) :
    p (k+1) = p k * ((2*k+1)/(2*k+2)) := by
  have ha := Nat.add_one_mul_choose_eq (2*k+1) k
  have hb := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at hb
  rw [show 2*k+1+1=2*(k+1) by omega] at ha
  have h1 := congrArg Nat.cast (α := ℕ) (β := ℝ) ha
  have h2 := congrArg Nat.cast (α := ℕ) (β := ℝ) hb
  push_cast at h1 h2
  unfold p
  rw [pow_succ]
  field_simp
  linear_combination -2 * h1 - 4 * h2

def pot (k : ℕ) : ℝ := (2*k+3)/3 * p k^5
theorem potential_step (k : ℕ) (hk : 1 ≤ k) :
    p k^5 + pot (k+1) ≤ pot k := by
  have hp : 0 ≤ p k := by unfold p; positivity
  have h : 1 + (2*((k:ℝ)+1)+3)/3 * ((2*k+1)/(2*k+2))^5 ≤ (2*(k:ℝ)+3)/3 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    apply sub_nonneg.mp
    push_cast
    field_simp
    ring_nf
    positivity
  unfold pot
  rw [ratio]
  push_cast
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hp 5)]

theorem finite_tail (m : ℕ) :
    (∑ i ∈ range m, p (i+2)^5) + pot (m+2) ≤ pot 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,show n+1+2=n+2+1 by omega]
    linarith only [ih, potential_step (n+2) (by omega)]

theorem five_cover (m : ℕ) :
    p 1^5 + (∑ i ∈ range m, p (i+2)^5) < 1 / 20 := by
  have hn : 0 ≤ pot (m+2) := by unfold pot p; positivity
  have small : p 1^5 + pot 2 < 1/20 := by norm_num [pot,p,Nat.choose]
  linarith only [finite_tail m,hn,small]

theorem four_insufficient : (1:ℝ)/20 < p 1^4 := by norm_num [p,Nat.choose]
end
end SignedProducts
#print axioms SignedProducts.signs_coincide
#print axioms SignedProducts.ratio
#print axioms SignedProducts.potential_step
#print axioms SignedProducts.five_cover
#print axioms SignedProducts.four_insufficient
