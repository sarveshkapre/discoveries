import Variation.Many
import Variation.Record

/-!
# Turning positive expected excess into a positive probability

On each finite sample space the expectation of the indicator is the
fraction of ordered parent histories satisfying the predicate. The
truncation lemma keeps constants independent of the current size.
-/

noncomputable section
namespace Variation

open scoped Classical

/-- The two trees are independent and both have n vertices. -/
def chance (n : ℕ) (E : Tree → Tree → Prop) :=
  pair n n (fun t u => if E t u then (1:ℝ) else 0)

theorem chance_mono (n : ℕ) {E F : Tree → Tree → Prop} (h : ∀ t u, E t u → F t u) :
    chance n E ≤ chance n F := by
  refine pair.mono fun t u _ _ => ?_
  split_ifs with e f <;> norm_num
  exact (f (h t u e)).elim

theorem U_nonneg (t u : Tree) : 0 ≤ U t u := (R_nonneg t u).trans (R_le_U t u)

private theorem truncate_point {p : ℕ} (hp : 2 ≤ p) {z r₀ T : ℝ} (hz : 0 ≤ z)
    (hr : 0 < r₀) (ht : 1 ≤ T) (t u : Tree) :
    surplus z t u / r₀ ≤ (U t u/r₀)^p / T +
      T*(if z < R t u then (1:ℝ) else 0) := by
  have pos : 0 < T := by linarith
  have w := div_nonneg (U_nonneg t u) hr.le
  have y := div_nonneg (pow_nonneg w p) pos.le
  split
  · rw [mul_one]
    have d : surplus z t u / r₀ ≤ U t u / r₀ :=
      div_le_div_of_nonneg_right (max_le (U_nonneg _ _)
        ((sub_le_self _ hz).trans (R_le_U _ _))) hr.le
    rcases le_total (U t u / r₀) T with e | e
    · exact d.trans (e.trans (le_add_of_nonneg_left y))
    refine d.trans (le_trans ?_ (le_add_of_nonneg_right pos.le))
    rw [le_div_iff₀ pos]
    exact (mul_le_mul_of_nonneg_left e w).trans
      ((sq (U t u / r₀)).ge.trans (pow_le_pow_right₀ (ht.trans e) hp))
  · next e =>
      rw [surplus,max_eq_left (sub_nonpos.mpr (le_of_not_gt e)),zero_div,mul_zero,add_zero]
      exact y

theorem truncate_mean {n p : ℕ} (hp : 2 ≤ p) {z r₀ T : ℝ} (hz : 0 ≤ z)
    (hr : 0 < r₀) (ht : 1 ≤ T) :
    excess n n z / r₀ ≤ moment U p n n / r₀^p / T +
      T*chance n (fun t u => z < R t u) := by
  have g := pair.mono (n := n) (m := n) (fun t u _ _ => truncate_point hp hz hr ht t u)
  simp_rw [div_pow] at g
  rw [pair.div,pair.add,pair.div,pair.div,pair.mul] at g
  exact g

/-- Constants for the truncation depend on the excess and the relative
moment bound. They are independent of the order of the trees. -/
theorem positive_chance {c M : ℝ} {p : ℕ} (hc : 0 < c) (hm : 0 < M) (hp : 2 ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z r₀ : ℝ}, 0 ≤ z → 0 < r₀ →
      c*r₀ ≤ excess n n z → moment U p n n ≤ (M*r₀)^p →
      δ ≤ chance n (fun t u => z < R t u) := by
  let T := 1+2*M^p/c
  have h : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have pos : 0 < T := zero_lt_one.trans_le h
  have a : M^p/T ≤ c/2 := by
    rw [div_le_iff₀ pos]
    unfold T
    field_simp
    linarith
  refine ⟨c/2/T,by positivity,fun {n z r₀} hz hr e u => ?_⟩
  rw [mul_pow] at u
  have v := (div_le_iff₀ (pow_pos hr p)).mpr u
  have w := (le_div_iff₀ hr).mpr e
  have g := truncate_mean (n := n) hp hz hr h
  rw [div_le_iff₀ pos, mul_comm _ T]
  linarith only [w,g,a,div_le_div_of_nonneg_right v pos.le]

end Variation
