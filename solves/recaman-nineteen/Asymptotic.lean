import Effective
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.LiminfLimsup

namespace WitnessDescent.Sequence
open Filter

lemma nonneg (N : ℕ) : 0 ≤ a N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [step]
    split
    · omega
    · rename_i hs
      exact le_of_not_gt (fun h => hs (Or.inl h))

noncomputable def ratio (n : ℕ) : ℝ := (a n : ℝ) / (n:ℝ)^2

theorem eventual {b : ℝ} (hb : 1/38 < b) : ∀ᶠ n in atTop, ratio n ≤ b := by
  have hp : 0 < 38*b - 1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1856/(38*b-1))
  rw [div_lt_iff₀ hp] at hk
  refine eventually_atTop.2 ⟨(k+1)*(k+1), fun n hn => ?_⟩
  have hkn := Nat.le_sqrt.mpr hn
  have h1 : (1:ℝ) ≤ n.sqrt := by exact_mod_cast (show 1 ≤ n.sqrt by omega)
  have h2 : (k:ℝ) ≤ n.sqrt := by exact_mod_cast (show k ≤ n.sqrt by omega)
  have h3 : (n.sqrt:ℝ)*n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hn' : 0 < (n:ℝ) := by nlinarith
  have h4 : 1856 ≤ (n.sqrt:ℝ)*(38*b-1) := by nlinarith
  have h5 : 464*((n.sqrt:ℝ)+3) ≤ n*(38*b-1) := by
    linarith only [h1,mul_le_mul_of_nonneg_right h3 hp.le,
      mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ n.sqrt by linarith)]
  have h6 : 38*(a n : ℝ) ≤ (n:ℝ)*n + 464*(n:ℝ)*(n.sqrt+3) := by
    exact_mod_cast finite_growth n
  apply (div_le_iff₀ (pow_pos hn' 2)).2
  linarith only [h6,mul_le_mul_of_nonneg_left h5 hn'.le]

theorem growth : limsup (fun n : ℕ => (a n : ℝ) / (n:ℝ)^2) atTop ≤ 1 / 38 := by
  have lo : ∀ n, (0:ℝ) ≤ ratio n :=
    fun n => div_nonneg (by exact_mod_cast nonneg n) (sq_nonneg _)
  have hi := eventual (b:=1) (by norm_num)
  exact (limsup_le_iff' (isCoboundedUnder_le_of_le atTop lo)
    (isBoundedUnder_of_eventually_le hi)).mpr fun _ hb => eventual hb

end WitnessDescent.Sequence
