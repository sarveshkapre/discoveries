import Mathlib

/-! A fractional choice of outside vertices. Degrees, row shifts and
    the ensuing payments are divided by the number of colors. -/
namespace FractionalPrice
noncomputable def choice (d n : ℝ) : ℝ := if d+1/7 < n then min 1 (2*n) else 0
noncomputable def paid (d n : ℝ) := choice d n * (n-d-1/7)

theorem bounds (d n : ℝ) (hn : 0 ≤ n) :
    0 ≤ choice d n ∧ choice d n ≤ 1 ∧ choice d n ≤ 2*n ∧ 0 ≤ paid d n := by
  unfold paid choice
  split_ifs with h
  · exact ⟨le_min (by norm_num) (by positivity),min_le_left ..,min_le_right ..,
      mul_nonneg (le_min (by norm_num) (by positivity)) (by linarith)⟩
  · simp only [zero_mul]
    exact ⟨le_rfl,by norm_num,by positivity,le_rfl⟩

theorem loss (d n : ℝ) :
    n - paid d n ≤ (1/2+d+1/7)^2/2 := by
  have q : n - 2*n*(n-d-1/7) ≤ (1/2+d+1/7)^2/2 := by
    nlinarith [sq_nonneg (2*n-(1/2+d+1/7))]
  have b : d+1/7 ≤ (1/2+d+1/7)^2/2 := by
    nlinarith [sq_nonneg (1/2-d-1/7)]
  unfold paid choice
  split_ifs with h
  · by_cases v : 1 ≤ 2*n
    · rw [min_eq_left v]
      linarith
    · rwa [min_eq_right (le_of_not_ge v)]
  · linarith

theorem two (d n m b : ℝ) (lo : -(73/1000) ≤ d) (hi : d ≤ 73/1000)
    (cover : 1+d ≤ b+n+m) :
    56/100 ≤ b + paid d n + paid d m := by
  have cut : 56/100 ≤ 1+d-(1/2+d+1/7)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  linarith [loss d n,loss d m]

theorem single (a b d : ℝ) (lo : -(73/1000) ≤ d)
    (ha : 3/10 ≤ a) (hab : a ≤ b)
    (blocked : 7*a*b ≤ 1) :
    a ≤ paid d (1+d-b) := by
  have hb : b ≤ 477/1000 := by nlinarith
  have sum : a+b ≤ 777/1000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ b-3/10 by linarith)]
  have e : choice d (1+d-b) ≥ 9/10 := by
    unfold choice
    rw [ite_eq_left (by linarith)]
    exact le_min (by norm_num) (by linarith)
  unfold paid
  nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+d-b-d-1/7 by linarith)]

#print axioms bounds
#print axioms loss
#print axioms two
#print axioms single
end FractionalPrice
