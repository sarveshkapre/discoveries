import Mathlib.Tactic

/-! Scalar certificates for the two-stage rare-label theorem. All quantities
are real. The clipped-occupancy reduction to these inequalities is given in
the accompanying manuscript. -/
namespace TripleMoment
noncomputable section

def b (k : ℝ) (r : ℕ) : ℝ := 1 - (k - 1)^(r - 1) / k^r

def cost (k : ℝ) (j : ℕ) : ℝ := b k (min j 3) / j

def line (k j : ℝ) : ℝ := (3-j)*b k 2/2 + (j-2)*b k 3/3

-- A line at the two candidate mark counts supports every integer count.
theorem count_support (k : ℝ) (hk : 2 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
    line k j ≤ cost k j := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ k = 2+x := ⟨k-2, by linarith, by ring⟩
  have h : (2:ℝ)+x ≠ 0 := by positivity
  rcases j with _|_|_|_|t
  · omega
  · norm_num [line,cost,b]
    field_simp
    ring_nf
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx]
  · norm_num [line,cost,b]
  · norm_num [line,cost,b]
  · have hj' : (0:ℝ) < (t:ℝ)+4 := by positivity
    simp only [cost,line,b]
    have hmin : min (t+4) 3 = 3 := Nat.min_eq_right (by omega)
    rw [hmin]
    push_cast
    norm_num
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

-- Once k reaches three, neither of the two required profile values decreases.
theorem compare_profiles (k : ℝ) (hk : 3 ≤ k) :
    b 3 2 ≤ b k 2 ∧ b 3 3 ≤ b k 3 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ k = 3+x := ⟨k-3, by linarith, by ring⟩
  constructor <;> apply sub_nonneg.mp <;> norm_num [b] <;>
    field_simp <;> ring_nf <;>
    nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) hx]

-- The two surviving mixtures have the claimed crossover.
theorem branch_difference (mu : ℝ) :
    line 3 (1+mu) - line 2 (1+mu) = (23-14*mu)/648 := by
  norm_num [line,b]
  ring

theorem two_branch (mu : ℝ) : line 2 (1+mu) = (11-2*mu)/24 := by
  norm_num [line,b]
  ring

theorem three_branch (mu : ℝ) : line 3 (1+mu) = (80-17*mu)/162 := by
  norm_num [line,b]
  ring

end
end TripleMoment
#print axioms TripleMoment.count_support
#print axioms TripleMoment.compare_profiles
#print axioms TripleMoment.branch_difference
#print axioms TripleMoment.two_branch
#print axioms TripleMoment.three_branch
