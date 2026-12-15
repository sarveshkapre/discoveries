import Energy
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p q : Point J} {d : ℕ}

lemma loss_id (p : Point J) (hq : Valid q) :
    stat (loss p) q = (Fintype.card J : ℚ) - stat p q := by
  simp [stat,loss,sub_mul,sum_sub_distrib,hq.mass]

lemma move_variance (hp : Valid p) (hq : Valid q) (hb : Budget p d)
    (h : stat (loss p) q = stat (loss p) p) :
    2 * normSq (q-p) ≤ d := by
  have e : normSq (q-p) = stat (loss p) p - stat (loss q) q := by
    rw [loss_id _ hq,loss_id _ hp] at h
    rw [loss_id _ hq,loss_id _ hp]
    unfold normSq
    rw [stat_sub,stat_comm _ q,stat_sub,stat_comm (q-p) p,stat_sub,stat_comm q p]
    linarith
  have h0 : 0 ≤ stat (loss q) q := sum_nonneg fun j _ =>
    sum_nonneg fun c _ => mul_nonneg (sub_nonneg.mpr (hq.le _ _)) (hq.nonneg _ _)
  linarith [total_expense hp hb]

def orthog {I : Type} (U : I → Point J) (v : Point J) (d : ℕ) (i : I) : Point J :=
  U i - (2*stat (U i) v / d) • v

lemma decrease {I : Type} [Fintype I] (U : I → Point J) (v : Point J) (hd : 0 < d)
    (h : 2 * normSq v ≤ d) :
    d * energy (orthog U v d) + 2 * (∑ i, (stat (U i) v)^2) ≤
    (d : ℚ) * energy U := by
  unfold energy
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold orthog
  rw [normSq_proj]
  have he : (0 : ℚ) < d := by exact_mod_cast hd
  have hmul := mul_le_mul_of_nonneg_left (show normSq v ≤ (d : ℚ)/2 by linarith)
    (sq_nonneg (2*stat (U i) v / d))
  calc
    _ ≤ (d : ℚ) * (normSq (U i) - 2*(2*stat (U i) v / d) * stat (U i) v +
          (2*stat (U i) v / d)^2 * (d/2)) + 2*(stat (U i) v)^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hmul _) (by positivity)) _
    _ = _ := by field_simp; ring

#print axioms move_variance
end
end Ternary
