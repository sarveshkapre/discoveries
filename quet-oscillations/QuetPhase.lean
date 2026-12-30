module

public import QuetRefine

@[expose] public section

/-!
# Normalized error and the parabolic phase

Write e(n)=E(n)/n. Inside a block the only rapidly varying term of e(n)
is the parabola of the relative offset. The background is a weighted sum
of past errors and a sum of squared lags.
-/

namespace Quet
open Real Filter Topology Finset
noncomputable section

def e (n : ℕ) := remainder n / (n:ℝ)
def scale (n : ℕ) := 1 + log (n:ℝ)
def phase (x : ℝ) := x^2 - x
def backgroundNum (p : ℕ) := 2*partialSum remainder p + lagEnergy p
def background (p : ℕ) := backgroundNum p / (p:ℝ)^2
def defect (n p j : ℕ) := e n + e p - background p - phase ((j:ℝ)/p) + 2/9

lemma e_mul (n : ℕ) : e n * (n:ℝ) = remainder n := by
  by_cases h : n = 0
  · simp [h]
  rw [e,div_mul_cancel₀ _ (by positivity)]

lemma scale_ge {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale n :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))

lemma scale_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : scale m ≤ scale n :=
  add_le_add_right (Real.log_le_log
    (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn)) _

lemma scale_small {n : ℕ} (h : (1:ℝ) ≤ n) : scale n ≤ 4 * fourth n := by
  have hu : 0 < fourth n := by linarith [fourth_ge h]
  have hh : fourth n ^ 4 = (n:ℝ) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,fourth_sq,Real.sq_sqrt (by positivity)]
  have he := Real.log_pow (fourth n) 4
  rw [hh] at he
  unfold scale
  norm_num at he
  linarith only [he, Real.log_le_sub_one_of_pos hu]

lemma fourth_tendsto : Tendsto fourth atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

structure Envelope (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ n : ℕ, 1 ≤ n → |e n| ≤ C * scale n

theorem envelope_exists : ∃ C, Envelope C := by
  obtain ⟨C,hC,h⟩ := weighted_bound
  refine ⟨C,by linarith,?_⟩
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : weight n ≤ scale n := max_le (scale_ge hn) (by unfold scale; linarith)
  rw [e,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (n:ℝ)]
  exact (h n hn).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by linarith)) hp.le)

lemma Envelope.pos {C : ℝ} (h : Envelope C) : 0 < C := by linarith [h.one]

lemma first_block {p : ℕ} (hp : 1 ≤ p) : Block (a p) p 0 := by
  have he := step hp
  have hh := increasing (Nat.lt_succ_self p)
  change a p < a (p+1) at hh
  rw [he] at hh
  exact ⟨hp,by simp,by omega⟩

lemma middle_block {p : ℕ} (hp : 1 ≤ p) : Block (a p + p/2) p (p/2) := by
  obtain ⟨r,j,hr,he,hj,hi⟩ := exists_block hp
  have ha : r ≤ a r := increasing.id_le r
  have hb := inc_le_self hr
  exact ⟨hp,rfl,by omega⟩

namespace Block
variable {n p j : ℕ} (h : Block n p j)
include h

lemma p_le_n : p ≤ n := le_trans (increasing.id_le p) (Nat.le.intro h.position)

lemma n_ge : 1 ≤ n := h.positive.trans h.p_le_n

lemma scale_bound : scale n ≤ 2*scale p := by
  have h1 := h.one_le
  have hn : (0:ℝ) < n := by exact_mod_cast h.n_ge
  have hp : (0:ℝ) < p := by linarith
  have hh : (n:ℝ) ≤ 2*(p:ℝ)^2 := by exact_mod_cast h.size_upper
  have hi := Real.log_le_log hn hh
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hi
  push_cast at hi
  unfold scale
  linarith only [hi,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),Real.log_nonneg h1]

lemma area_change : |(p:ℝ)^2-2*n| ≤ 9 * p * √p := by
  have hi := h.change_of_variable
  rw [root_sq] at hi
  obtain ⟨hl,hu⟩ := deficit_bound h.positive
  have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (Real.one_le_sqrt.mpr h.one_le)
  rw [abs_le]
  constructor <;> linarith only [hi,hl,hu,h.offset_le,hh,h.one_le,Nat.cast_nonneg (α := ℝ) j]

lemma defect_identity : (p:ℝ)^2 * defect n p j =
    ((p:ℝ)^2-2*n)*e n + 2*(remainder n - transfer remainder p -
      ((-(p:ℝ)*j + lagEnergy p + (j:ℝ)^2)/2 - (p:ℝ)^2/9)) := by
  have hp : (0:ℝ) < p := by linarith [h.one_le]
  rw [defect,phase,background,backgroundNum,transfer,← e_mul n,← e_mul p]
  field_simp
  ring

/-- Quantitative phase law, including the change from p²/2 to n. -/
theorem defect_bound {C : ℝ} (hc : Envelope C) :
    |defect n p j| ≤ (4000+108*C) / fourth p := by
  have hc0 : 0 < C := by linarith [hc.one]
  have hp := h.one_le
  have ht : 0 < fourth p := by linarith [fourth_ge hp]
  have hi : |e n| ≤ C * (12*fourth p) :=
    (hc.bound n h.n_ge).trans (mul_le_mul_of_nonneg_left
      (by linarith only [h.scale_bound,scale_small hp,fourth_ge hp]) hc0.le)
  have hh : |((p:ℝ)^2-2*n)*e n| ≤ 108*C*budget p := by
    rw [abs_mul,budget]
    exact (mul_le_mul h.area_change hi (abs_nonneg _) (by positivity)).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^2 by nlinarith)
  rw [← abs_of_pos (show 0 < (p:ℝ)^2 by nlinarith),← abs_mul,
    abs_of_pos (show 0 < (p:ℝ)^2 by nlinarith),h.defect_identity]
  rw [show (p:ℝ)^2*((4000+108*C)/fourth p) = (4000+108*C)*budget p by
    rw [← budget_mul]; field_simp]
  have hi' := h.refined_transfer
  rw [abs_le] at hh hi' ⊢
  constructor <;> linarith only [hh,hi']

end Block
end
end Quet
