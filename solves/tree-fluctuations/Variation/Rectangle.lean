import Variation.Boost

/-!
# From square estimates to rectangular estimates

A ceiling on all future square means gives decay in the two smaller
side lengths. No regular variation of the mean is assumed.
-/

noncomputable section
namespace Variation
open Real

/-- The power ceiling begins at N. It need not be sharp at any size. -/
def Ceiling (N : ℕ) (a D : ℝ) : Prop :=
  ∀ m : ℕ, N ≤ m → r m m ≤ D*(m:ℝ)^a

/-- Relative weight of one tree. -/
def share (b : ℝ) (i s : ℕ) := ((i:ℝ)/s)^b

theorem share_nonneg (b : ℝ) (i s : ℕ) : 0 ≤ share b i s := by
  unfold share
  positivity

theorem share_self (b : ℝ) {i : ℕ} (hi : 0 < i) : share b i i = 1 := by
  rw [share,div_self (by positivity : (i:ℝ) ≠ 0),one_rpow]

theorem share_le {b : ℝ} (hb : 0 ≤ b) {i s : ℕ} (h : i ≤ s) (hs : 0 < s) : share b i s ≤ 1 :=
  rpow_le_one (by positivity) ((div_le_one (by positivity : 0 < (s:ℝ))).mpr
    (Nat.cast_le.mpr h)) hb

theorem share_mul (b : ℝ) (i s : ℕ) {j : ℕ} (hj : 0 < j) :
    share b i j * share b j s = share b i s := by
  rw [share,share,share, ← mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ (by positivity : (j:ℝ) ≠ 0)]

namespace Gain

variable {a D : ℝ} (g : Gain a) {N : ℕ}

def b := log g.factor / log (g.jump:ℝ) / 2

theorem jump_gt : 1 < (g.jump:ℝ) := by
  exact_mod_cast (show 1 < g.jump by have := g.pos; unfold jump; omega)

theorem b_pos : 0 < g.b := by
  have := log_pos g.jump_gt
  have := log_pos g.factor_gt
  unfold b
  positivity

theorem price : (g.jump:ℝ)^(2*g.b) = g.factor := by
  have w := log_pos g.jump_gt
  have v : 0 < g.factor := lt_trans zero_lt_one g.factor_gt
  rw [rpow_def_of_pos (lt_trans zero_lt_one g.jump_gt), b,
    show 2*(log g.factor / log (g.jump:ℝ) / 2) = log g.factor / log (g.jump:ℝ) by ring,
    mul_div_cancel₀ _ w.ne',exp_log v]

/-- Each full jump inside the smaller budget pays for one more factor. -/
theorem blocks (H : Ceiling N a D) (k : ℕ) {i s : ℕ} (hi : 0 < i)
    (hN : N ≤ s) (hs : 2*g.K ≤ s) (fit : g.jump^k * i ≤ s) :
    g.factor^k * r i s ≤ D*(s:ℝ)^a := by
  induction k generalizing i s with
  | zero =>
    simp only [pow_zero, one_mul] at fit ⊢
    have ps : 0 < s := by omega
    exact (r_mono hi ps fit le_rfl).trans (H _ hN)
  | succ k ih =>
    let M := s+s/g.K
    have w : s ≤ M := Nat.le_add_right _ _
    have ps : 0 < s := hi.trans_le (by
      exact le_trans (Nat.le_mul_of_pos_left i (by have := g.pos; unfold jump; positivity)) fit)
    have hj : 0 < g.jump := by have := g.pos; unfold jump; omega
    have f : g.jump^k * (g.jump*i) ≤ M := by
      rw [← mul_assoc, ← pow_succ]
      exact fit.trans w
    have h := ih (Nat.mul_pos hj hi) (hN.trans w) (hs.trans w) f
    have z := (mul_le_mul_of_nonneg_left (g.increase hs hi)
      (pow_nonneg (lt_trans zero_lt_one g.factor_gt).le k)).trans h
    have p : 0 < ((M:ℝ)/s)^a := by have := ps.trans_le w; positivity
    apply le_of_mul_le_mul_right _ p
    calc
      _ = g.factor^k * (g.factor * ((M:ℝ)/s)^a * r i s) := by rw [pow_succ]; ring
      _ ≤ D*(M:ℝ)^a := z
      _ = _ := by
        rw [mul_assoc, ← mul_rpow (by positivity) (by positivity),
          mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)]

theorem unequal (H : Ceiling N a D) {s i : ℕ} (hN : N ≤ s) (hs : 2*g.K ≤ s)
    (hi : 0 < i) (h : i ≤ s) :
    r i s ≤ (g.factor * (D*(s:ℝ)^a)) * (share g.b i s)^2 := by
  have ps := hi.trans_le h
  have w : 1 ≤ (s:ℝ)/i := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr h)
  obtain ⟨k,hk,hu⟩ := exists_nat_pow_near w g.jump_gt
  rw [le_div_iff₀ (by positivity : 0 < (i:ℝ))] at hk
  have fit : g.jump^k * i ≤ s := by exact_mod_cast hk
  have q := g.blocks H k hi hN hs fit
  have v : 1 ≤ g.factor^(k+1) * share g.b i s ^ 2 := by
    rw [← g.price, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ g.jump), mul_comm (2*g.b),
      Real.rpow_mul (by positivity),rpow_natCast,share,
      ← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat, mul_comm g.b,
      ← mul_rpow (by positivity) (by positivity)]
    apply one_le_rpow
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      exact (div_lt_iff₀ (by positivity : 0 < (i:ℝ))).mp hu |>.le
    · exact mul_nonneg (by norm_num) g.b_pos.le
  have p := mul_le_mul_of_nonneg_left v (r_nonneg i s)
  have d := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q (lt_trans zero_lt_one g.factor_gt).le)
    (sq_nonneg (share g.b i s))
  rw [pow_succ] at p
  linarith only [p,d]

theorem rectangle (H : Ceiling N a D) {s i j : ℕ} (hN : N ≤ s) (hs : 2*g.K ≤ s)
    (hi : 0 < i) (hj : 0 < j) (u : i ≤ s) (v : j ≤ s) :
    r i j ≤ g.factor * (D*(s:ℝ)^a) * (share g.b i s * share g.b j s) := by
  have ps := hi.trans_le u
  have pos := (r_nonneg s s).trans (H s hN)
  have d := mul_nonneg (lt_trans zero_lt_one g.factor_gt).le pos
  have mon : Monotone (fun l : ℕ => share g.b l s) := by
    intro x y e
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (Nat.cast_le.mpr e)
      (by positivity)) g.b_pos.le
  rcases le_total i j with e | e
  · refine ((r_mono hi hj le_rfl v).trans (g.unequal H hN hs hi u)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mon e) (share_nonneg _ _ _)) d
  · rw [r_symm]
    refine ((r_mono hj hi le_rfl u).trans (g.unequal H hN hs hj v)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mon e) (share_nonneg _ _ _)) d

end Gain
end Variation
