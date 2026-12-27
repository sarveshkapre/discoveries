import Variation.Recurrence

/-!
# Working inside a square of budgets

The envelope B supplies just a first moment. For any smaller pair of
sizes we pay once for each fraction of the corresponding host.
-/

noncomputable section
namespace Variation

structure Box where
  N : ℕ
  npos : 0 < N
  b : ℝ
  bpos : 0 < b
  D : ℝ
  dpos : 0 < D
  bound : ∀ {n m : ℕ}, 0 < n → 0 < m → n ≤ N → m ≤ N →
    r n m ≤ D * (share b n N * share b m N)

namespace Box
variable (B : Box) {n m i j : ℕ}

def W (n m : ℕ) := B.D * (share B.b n B.N * share B.b m B.N)

theorem first (hn : 0 < n) (hm : 0 < m) (u : n ≤ B.N) (v : m ≤ B.N) :
    r n m ≤ B.W n m := B.bound hn hm u v

theorem nonneg (n m : ℕ) : 0 ≤ B.W n m :=
  mul_nonneg B.dpos.le (mul_nonneg (share_nonneg _ _ _) (share_nonneg _ _ _))

theorem one (hn : 0 < n) (hm : 0 < m) (u : n ≤ B.N) (v : m ≤ B.N) :
    1 ≤ B.W n m := (r_one hn hm).trans (B.first hn hm u v)

theorem pos (hn : 0 < n) (hm : 0 < m) : 0 < B.W n m := by
  have := B.npos
  have := B.dpos
  unfold W share
  positivity

@[simp] theorem diag : B.W B.N B.N = B.D := by
  simp [W,share_self B.b B.npos]

theorem part (hn : 0 < n) (hm : 0 < m) (i j : ℕ) :
    B.W i j = B.W n m * (share B.b i n * share B.b j m) := by
  unfold W
  rw [show share B.b i B.N = share B.b i n * share B.b n B.N from
    (share_mul _ _ _ hn).symm,
    show share B.b j B.N = share B.b j m * share B.b m B.N from (share_mul _ _ _ hm).symm]
  ring

theorem left (hn : 0 < n) (i m : ℕ) :
    B.W i m = B.W n m * share B.b i n := by
  rw [W,W, ← share_mul B.b i B.N hn]
  ring

theorem right (hm : 0 < m) (n j : ℕ) :
    B.W n j = B.W n m * share B.b j m := by
  rw [W,W, ← share_mul B.b j B.N hm]
  ring

theorem mono (hi : i ≤ n) (hj : j ≤ m) : B.W i j ≤ B.W n m := by
  have h : Monotone (fun k => share B.b k B.N) :=
    fun _ _ e => Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity)) B.bpos.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h hi) (h hj) (share_nonneg _ _ _)
    (share_nonneg _ _ _)) B.dpos.le

end Box

/-- A product bound on a pair of marked branches. -/
theorem product_sum {n m : ℕ} {w : ℕ → ℕ → ℝ} {C b : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 ≤ C) (hb : 0 < b)
    (h : ∀ i j, 0 < i → 0 < j → i < n → j < m →
      w i j ≤ C*(share b i n * share b j m)) :
    mass n (fun i => mass m (w i)) ≤ C*(1/b)^2 := by
  have inner (i : ℕ) (hi : 0 < i) (inN : i < n) :
      mass m (w i) ≤ (C*(1/b))*share b i n := by
    refine le_trans (mass_mono (g := fun j => (C*share b i n)*share b j m)
      (fun j hj jm => (h _ _ hi hj inN jm).trans (by rw [mul_assoc]))) ?_
    rw [mass_mul, mul_right_comm C (1/b)]
    exact mul_le_mul_of_nonneg_left (share_mass hb hm)
      (mul_nonneg hc (share_nonneg _ _ _))
  refine (mass_mono inner).trans ?_
  rw [mass_mul, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (share_mass hb hn) (by positivity)

end Variation
