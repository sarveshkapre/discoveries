module

public import QuetTransmission

@[expose] public section

/-!
# Square-root scales and where to stop

Let x_i be the i-th iterated square root, starting at x. The final index
is the first i with √x_i ≤ 2^i, or equivalently log x ≤ 2 i 2^i log 2.
-/

namespace Quet
open Real Filter Topology Finset
noncomputable section

def zoom (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => √(zoom x i)

lemma zoom_ge {x : ℝ} (hx : 1 ≤ x) (i : ℕ) : 1 ≤ zoom x i := by
  induction i with
  | zero => exact hx
  | succ i ih => exact Real.one_le_sqrt.mpr ih

lemma zoom_anti {x : ℝ} (hx : 1 ≤ x) : Antitone (zoom x) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [zoom]
  have ht := zoom_ge hx i
  nlinarith [Real.sq_sqrt (show 0 ≤ zoom x i by linarith)]

lemma zoom_log {x : ℝ} (hx : 1 ≤ x) (i : ℕ) : log x = 2^i * log (zoom x i) := by
  induction i with
  | zero => simp [zoom]
  | succ i ih =>
    rw [zoom,Real.log_sqrt (by linarith [zoom_ge hx i]),pow_succ]
    linarith only [ih]

def threshold (i : ℕ) := (2:ℝ)^i * (2*i*log 2)

lemma threshold_lower (i : ℕ) : (2:ℝ)^i*i ≤ threshold i := by
  unfold threshold
  exact mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_mul_of_nonneg_left Means.half_log_two (Nat.cast_nonneg (α := ℝ) i)]) (by positivity)

lemma threshold_mono : Monotone threshold := by
  intro i j hij
  have hl : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  unfold threshold
  gcongr
  norm_num

lemma threshold_exists (x : ℝ) : ∃ i : ℕ, log x ≤ threshold i := by
  obtain ⟨i,hi⟩ := exists_nat_gt (log x)
  exact ⟨i,hi.le.trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (threshold_lower i))⟩

def depth (x : ℝ) : ℕ := Nat.find (threshold_exists x)

lemma depth_le {x : ℝ} {k : ℕ} (h : log x ≤ threshold k) : depth x ≤ k :=
  Nat.find_min' (threshold_exists x) h

lemma depth_spec (x : ℝ) : log x ≤ threshold (depth x) := Nat.find_spec (threshold_exists x)

lemma zoom_test {x : ℝ} (hx : 1 ≤ x) (i : ℕ) :
    √(zoom x i) ≤ 2^i ↔ log x ≤ threshold i := by
  have ht : 0 < zoom x i := by linarith [zoom_ge hx i]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_sqrt ht.le,Real.log_pow,
    zoom_log hx i,threshold,mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^i)]
  constructor <;> intro h <;> linarith only [h]

lemma zoom_end {x : ℝ} (hx : 1 ≤ x) :
    √(zoom x (depth x)) ≤ 2^depth x := (zoom_test hx _).mpr (depth_spec x)

lemma zoom_before {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : k < depth x) :
    2^k < √(zoom x k) := by
  by_contra! h
  exact (not_le_of_gt hk) (depth_le ((zoom_test hx k).mp h))

lemma zoom_min {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^depth x ≤ 2 * zoom x (depth x) := by
  generalize he : depth x = k
  cases k with
  | zero => rw [pow_zero,zoom]; linarith
  | succ k =>
    rw [zoom,pow_succ]
    linarith only [zoom_before hx (show k < depth x by omega)]

lemma start_tends : Tendsto (fun n : ℕ => start n) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop 3,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (3*b))] with n hn hb
  have hh := clock_hi (start_ge hn)
  rw [clock_start] at hh
  change 3*b ≤ (n:ℝ) at hb
  linarith

lemma depth_tends : Tendsto (fun n : ℕ => depth (start n)) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [(Real.tendsto_log_atTop.comp start_tends).eventually
    (eventually_gt_atTop (threshold k))] with n hn
  by_contra! he
  exact (not_le_of_gt hn) ((depth_spec (start n)).trans (threshold_mono he.le))

/-- A common error for every summand, including the last concentrated term. -/
def decay (x : ℝ) := 1 / (zoom x (depth x))^(1/8:ℝ)

lemma decay_pos {x : ℝ} (hx : 1 ≤ x) : 0 < decay x := by
  have ht : 0 < zoom x (depth x) := by linarith [zoom_ge hx (depth x)]
  unfold decay
  positivity

lemma decay_le {x : ℝ} (hx : 1 ≤ x) :
    decay x ≤ 2 / ((2:ℝ)^(1/8:ℝ))^depth x := by
  rw [decay, div_le_div_iff₀
    (Real.rpow_pos_of_pos (by linarith [zoom_ge hx (depth x)]) _) (by positivity),one_mul]
  have hz : 0 < zoom x (depth x) := by linarith [zoom_ge hx (depth x)]
  have hi := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(depth x))
    (zoom_min hx) (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.mul_rpow (by norm_num) hz.le, ← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
    mul_comm ((depth x:ℕ):ℝ),Real.rpow_mul_natCast (by norm_num)] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (1/8:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

lemma accumulated_decay : Tendsto (fun n : ℕ =>
    ((depth (start n):ℝ)+1)*decay (start n)) atTop (𝓝 0) := by
  have h : 1 < (2:ℝ)^(1/8:ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hh := ((tendsto_pow_const_div_const_pow_of_one_lt 1 h).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 h)).mul_const (2:ℝ)
  simp only [pow_one,pow_zero,zero_add,zero_mul] at hh
  refine squeeze_zero' ?_ ?_ (hh.comp depth_tends)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact mul_nonneg (by positivity) (decay_pos (start_ge hn)).le
  filter_upwards [eventually_ge_atTop 3] with n hn
  simpa only [Function.comp_apply] using
    (mul_le_mul_of_nonneg_left (decay_le (start_ge hn))
      (by positivity : 0 ≤ (depth (start n):ℝ)+1)).trans_eq
        (by ring :
          ((depth (start n):ℝ)+1)*(2/((2:ℝ)^(1/8:ℝ))^depth (start n)) =
          ((depth (start n):ℝ)/((2:ℝ)^(1/8:ℝ))^depth (start n)+
          1/((2:ℝ)^(1/8:ℝ))^depth (start n))*2)

end
end Quet
