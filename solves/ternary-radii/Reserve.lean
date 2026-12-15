import NoFree
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

/-- Scaled sum of squared errors on the rows after the prefix.
Fixed columns have been removed and their contribution is in a. -/
def spent (P : Plan) (v : Rows J) (x : Point J) (a : Targets) :=
  ∑ j : Fin (P.B-P.s), ∑ c : Color,
    ((price P (.inl j))⁻¹ * (massAt v x (row P (.inl j)) c -
      center (a (row P (.inl j)) c)))^2

lemma keep_score (hs : Stage u 400 p) (hf : Frame P u p q d b h)
    (hl : P.L = 0) (hb : 37/100 ≤ b) (hh : h ≤ 57)
    (R : J → Prop) (z : {j // ¬ R j} → Color) (hz : restrictTo q (fun j => ¬R j) = test z)
    (a : Targets)
    (he : ∀ i c, massAt u q i c - avg J = massAt (part u R) (restrictTo q R) i c - center (a i c)) :
    spent P (part u R) (restrictTo q R) a +
      (37/100)*stat (loss (restrictTo q R)) (restrictTo q R) ≤ 57 := by
  have e (j : Fin (P.B-P.s)) (c : Color) :
      (price P (.inl j))⁻¹ * (massAt (part u R) (restrictTo q R) (row P (.inl j)) c -
        center (a (row P (.inl j)) c)) =
      err (meters P u) (base P u p) q (.inl j,c) := by
    have lo : 0 < row P (.inl j) := by simp [row]
    have hi : row P (.inl j) ≤ 400 := by
      have := P.maxB
      simp only [row,Sum.elim_inl]
      omega
    rw [←he,←hs.exactRows _ lo hi c]
    simp only [err,meters,base,scale_stat,massAt,mul_sub]
  have ht : spent P (part u R) (restrictTo q R) a ≤ risk (meters P u) (base P u p) q := by
    unfold spent risk
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp only [e]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have g := hf.reserve
  rw [bank,hl,mul_zero,add_zero] at g
  rw [← remaining_variance R z hz]
  linarith only [ht,hh,g,mul_le_mul_of_nonneg_right hb (variance_nonneg hf.valid)]

/-- The extra score bound excludes the Walsh example even if only the
first 92 rows after the prefix are used. This makes no claim of sufficiency
of that bound alone. -/
theorem exclude (P : Plan) (hs : P.s = 18) (ha : P.a = 4) (hb : 110 ≤ P.B) :
    92 ≤ spent P Walsh.v Walsh.x Walsh.a := by
  have g (j : Fin (P.B-P.s)) : (1:ℚ) ≤ ∑ c : Color,
      ((price P (.inl j))⁻¹ * (massAt Walsh.v Walsh.x (row P (.inl j)) c -
        center (Walsh.a (row P (.inl j)) c)))^2 := by
    apply le_trans _ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (0:Color)))
    rw [Walsh.shift0 _ (by simp [row,hs]; omega)]
    have h : (row P (.inl j) : ℚ) - 4 = price P (.inl j) := by
      simp only [row,price,Sum.elim_inl,hs,ha]
      norm_num
      ring
    rw [h,inv_mul_cancel₀ (price_pos P _).ne',one_pow]
  have e := sum_le_sum (s := univ) (fun j _ => g j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  exact le_trans (by exact_mod_cast (show 92 ≤ P.B-P.s by omega)) e

#print axioms keep_score
#print axioms exclude

end
end Ternary.Quad.Radii
