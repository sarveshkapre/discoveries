import Tariff
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

def potential (s : Bag) : ℝ :=
  2^(card s) / bulk s * ((s.prod:ℝ) / peak s)^3

lemma cap_volume (hx : High 1 x) :
    (2:ℝ)^card x / bulk x ≤ (x.prod:ℝ)^5 := by
  induction x using Multiset.induction_on with
  | empty => simp [bulk]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := high_cons.mp hx
    have hp := pos ha
    have h : 2 / mass a ≤ (a:ℝ)^5 := by
      have u := minimum a
      have ma : (2:ℝ) ≤ a := by exact_mod_cast ha
      have pa : (0:ℝ) < a := by linarith
      rw [div_le_iff₀ hp]
      apply le_trans _ (mul_le_mul_of_nonneg_left u (pow_nonneg pa.le 5))
      unfold seed;field_simp;exact ma
    rw [card_cons,pow_succ',front,prod_cons,Nat.cast_mul,mul_pow,←div_mul_div_comm]
    exact mul_le_mul h (ih hs)
      (div_nonneg (by positivity) (bulk_pos hs).le) (by positivity)

lemma peak_pos (hx : High 1 x) (hn : 0 < card x) : 1 ≤ (peak x:ℝ) := by
  obtain ⟨a,h⟩ := card_pos_iff_exists_mem.mp hn
  exact_mod_cast (hx a h).le.trans (le_peak h)

lemma potential_upper (hx : High 1 x) (hn : 0 < card x) :
    potential x ≤ (x.prod:ℝ)^8 := by
  have p := peak_pos hx hn
  rw [potential,show 8=5+3 by decide,pow_add]
  exact mul_le_mul (cap_volume hx)
    (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) p) _)
    (by positivity) (by positivity)

lemma top_peak (hm : ∀ a ∈ x, a ≤ w) : peak (w ::ₘ x) = w := by
  apply le_antisymm _ (le_peak (by simp))
  apply Finset.sup_le
  intro a ha
  rcases mem_cons.mp (mem_toFinset.mp ha) with rfl|h
  · exact le_rfl
  exact hm a h

lemma potential_single (hw : 1 < w) : 1 ≤ potential (w ::ₘ 0) := by
  have pw : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by omega)
  have hh : peak (w ::ₘ 0) = w := top_peak (by simp)
  simp only [potential,card_cons,card_zero,zero_add,pow_one,prod_cons,prod_zero,
    mul_one,hh,div_self pw.ne',one_pow,bulk,map_cons,map_zero]
  rw [le_div_iff₀ (pos hw)]
  linarith [cap hw]

lemma priced (hw : 1 < w) (hx : High 1 x)
    (hm : ∀ a ∈ x, a ≤ w) (h : up (w ::ₘ x) t) :
    |(Krow w t x : ℝ)| * potential t = ticket w x t * potential (w ::ₘ x) := by
  have hs := high_cons.mpr ⟨hw,hx⟩
  have p := bulk_pos hs
  have q := bulk_pos (high_mono hs h)
  have r : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by omega)
  have u : 0 < (peak t:ℝ) := by
    have := peak_pos (high_mono hs h) (nonzero_up (by simp) h);linarith
  rw [ticket,fare,potential,potential,top_peak hm,←up_prod h,
    pow_sub₀ 2 (by norm_num : (2:ℝ) ≠ 0) (up_card h)]
  field_simp

#print axioms potential_upper
#print axioms priced
end Tree

end
end FactorPoset.Filter
