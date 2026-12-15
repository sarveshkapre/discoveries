import StarPacking
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Inward
open Finset
variable {α : Type*} [DecidableEq α]

/-- The price per omitted edge applies even with nonuniform scores. -/
theorem weighted (S : Finset α) (f : α → α) (loop : ∀ i ∈ S, f i ≠ i)
    (v : α → ℝ) (L : ℝ) (pos : 0 ≤ L) (bound : ∀ i ∈ S, v i ≤ L) :
    ∃ K ⊆ S, Disjoint K (K.image f) ∧
      ∑ i ∈ S, v i ≤ ∑ i ∈ K, v i + ((K.image f).card : ℝ) * (2*L) := by
  obtain ⟨K,h,d,b⟩ := star_packing S f loop
  refine ⟨K,h,d,?_⟩
  have e : (S \ K).card ≤ (K.image f).card * 2 := by
    rw [card_sdiff_of_subset h]
    omega
  have p : ((S \ K).card : ℝ) ≤ ((K.image f).card : ℝ)*2 := by exact_mod_cast e
  have u : ∑ i ∈ S \ K, v i ≤ ∑ _i ∈ S \ K, L :=
    sum_le_sum fun i hi => bound i (mem_sdiff.mp hi).1
  rw [sum_const,nsmul_eq_mul] at u
  rw [← sum_sdiff h,add_comm]
  apply add_le_add_right
  rw [← mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_right p pos)

/-- After fixing two distinct labels per star (one center and one
    distinguished leaf), choices of extra labels cancel the corresponding
    factor in the uniform permutation probability. -/
theorem extra_slots (n stars extra : ℕ) :
    n.descFactorial (2*stars+extra) =
    n.descFactorial (2*stars) * (n-2*stars).descFactorial extra := by
  induction extra with
  | zero => simp
  | succ e ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
    ring

theorem cancel_slots (n stars extra : ℕ) (h : 2*stars+extra ≤ n) :
    (((n-2*stars).descFactorial extra : ℕ) : ℝ) / n.descFactorial (2*stars+extra) =
    1 / (n.descFactorial (2*stars) : ℝ) := by
  have g : (0 : ℝ) < ((n - 2 * stars).descFactorial extra : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show extra ≤ n-2*stars by omega)
  rw [extra_slots,Nat.cast_mul,mul_comm (_:ℝ) _,one_div]
  exact (div_mul_cancel_left₀ g.ne' _)

end Inward
#print axioms Inward.weighted
#print axioms Inward.cancel_slots
