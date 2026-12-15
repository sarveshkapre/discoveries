import Signed
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma toll_eq (s : Bag) : toll s = bulk s / 8^card s := by
  rw [toll,load,div_div,←mul_pow]
  norm_num

theorem lower (hs : High 1 s) : 1 ≤ toll s * (s.prod:ℝ)^7 := by
  induction s using Multiset.induction_on with
  | empty => simp [toll_eq,bulk]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := high_cons.mp hs
    have h : (1:ℝ) ≤ mass a / 8 * (a:ℝ)^7 := by
      have ma : (2:ℝ) ≤ a := by exact_mod_cast ha
      have pa : (0:ℝ) < a := by linarith
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (minimum a) (by norm_num : (0:ℝ) ≤ 8))
        (pow_nonneg pa.le 7))
      unfold seed
      field_simp
      exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) ma 3)
    have e : toll (a ::ₘ s) = mass a / 8 * toll s := by
      rw [toll_eq,toll_eq,front,card_cons,pow_succ',div_mul_div_comm]
    rw [e,prod_cons,Nat.cast_mul,mul_pow,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le h (ih hs)

theorem volume (hs : High 1 s) (nz : s ≠ 0) :
    ∑ t ∈ cone s, toll t ≤ 1/12 := by
  obtain ⟨A,cv,cost⟩ := one_root s.prod
  have sub : cone s ⊆ insert (s.prod ::ₘ 0) A := by
    intro t m
    have u := mem_cone.mp m
    have n := nonzero_up (card_pos.mpr nz) u
    have e := (up_prod u).symm
    by_cases h : 2 ≤ card t
    · exact Finset.mem_insert_of_mem (cv t (high_mono hs u) e h)
    obtain ⟨a,m⟩ := card_pos_iff_exists_mem.mp n
    obtain ⟨r,rfl⟩ := exists_cons_of_mem m
    have z : r = 0 := card_eq_zero.mp (by rw [card_cons] at h;omega)
    simp [z] at e
    simp [z,e]
  calc
    _ ≤ ∑ t ∈ cone s, load t / 2 := by
      refine Finset.sum_le_sum fun t m => div_le_div_of_nonneg_left (lnonneg t) (by norm_num) ?_
      exact le_self_pow₀ (by norm_num) (nonzero_up (card_pos.mpr nz) (mem_cone.mp m)).ne'
    _ = total (cone s) / 2 := (Finset.sum_div _ _ _).symm
    _ ≤ _ := by
      have l := (mono sub).trans (plus_one _ _)
      rw [lone] at l
      linarith [cap (greater hs nz)]

#print axioms lower
#print axioms volume
end Reverse

end
end FactorPoset.Filter
