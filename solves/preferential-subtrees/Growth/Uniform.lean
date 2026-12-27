import Growth.Exchange

/-!
# Equal ranks for uniform attachment

The equal-rank equation reduces to a geometric series. This example
also supplies an explicit input to the finite exchange calculation.
-/

noncomputable section
open Real

namespace PA.BirthRate

theorem uniform_birth (s : ℝ) (n : ℕ) :
    uniform.birth s n = ((1+s)⁻¹)^n := by
  induction n with
  | zero => simp [birth]
  | succ n ih =>
    rw [birth, ih, pow_succ]
    simp [uniform, rate]

/-- In k uniform trees the reference time discount is 2^(1/k)-1. -/
def uniformRank (k : ℕ) := (2:ℝ)^((k:ℝ)⁻¹) - 1

theorem uniformRank_pos {k : ℕ} (hk : 0 < k) : 0 < uniformRank k :=
  sub_pos.mpr (one_lt_rpow (by norm_num) (by positivity))

theorem uniform_root {k : ℕ} (hk : 0 < k) :
    uniform.canonical k (uniformRank k) = 1 := by
  have h : ((1+uniformRank k)⁻¹)^k = (2:ℝ)⁻¹ := by
    rw [inv_pow, uniformRank, add_sub_cancel, rpow_inv_natCast_pow (by norm_num) hk.ne']
  have term (i : ℕ) : uniform.birth (uniformRank k) (i+1)^k = ((2:ℝ)⁻¹)^i * 2⁻¹ := by
    rw [uniform_birth, ← pow_mul, Nat.mul_comm, pow_mul, h, pow_succ]
  simp only [canonical, term]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem uniform_exchange {k : ℕ} (hk : 2 ≤ k) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ n : ℕ, 2 ≤ n ∧ 1 < uniform.exchange k (uniformRank k) R n := by
  have pos : 0 < k := by omega
  exact uniform.finite_exchange hk
    (mul_pos (Nat.cast_pos.mpr pos) (uniformRank_pos pos)) (uniform_root pos)

end PA.BirthRate
