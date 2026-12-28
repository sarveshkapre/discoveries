import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Increasing ratios in the five-step diagonal walk

We use Heinz's recurrence for A339390 normalized by b(n) = n a(n).
See the accompanying proof for its derivation from the path model.
-/

noncomputable section

namespace PathRatio

open Filter Topology

def poly (x : ℝ) : ℝ := (x ^ 2 - x - 1) ^ 3 - 27 * x ^ 5

def Root (x : ℝ) : Prop :=
  29.9944461345 ≤ x ∧ x ≤ 29.9944461346 ∧ poly x = 0

theorem root_exists : ∃ x, Root x := by
  have hc : Continuous poly := by unfold poly; fun_prop
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc
    (show (29.9944461345 : ℝ) ≤ 29.9944461346 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (poly 29.9944461345) (poly 29.9944461346) by
      constructor <;> norm_num [poly])
  exact ⟨x, hx.1, hx.2, eq⟩

variable {x : ℝ}

private theorem Root.large (hx : Root x) : 29 ≤ x := by linarith [hx.1]

private theorem Root.fixed (hx : Root x) :
    x = 30 - 5 * (1 / x) ^ 2 + 3 * (1 / x) ^ 4 + (1 / x) ^ 5 := by
  have hp : 0 < x := by linarith [hx.large]
  have eq := hx.2.2
  unfold poly at eq
  field_simp
  linear_combination eq

def weight (t : ℝ) := t * (t - 1)

/-- Weight times the difference between a coefficient and its limit. -/
def error (t j p d : ℝ) :=
  (t - 1) * (p - d * (3 * t - 4) * (3 * t - 7) * t * (t - j)) /
    ((3 * t - 4) * (3 * t - 7) * (t - j))

def p₁ (t : ℝ) := (3 * t - 7) * (3 * t - 2) * (30 * t ^ 2 - 50 * t + 13)
def p₂ (t : ℝ) := -(3 * t - 2) * (3 * t - 5)
def p₃ (t : ℝ) := -(45 * t ^ 4 - 300 * t ^ 3 + 677 * t ^ 2 - 560 * t + 108)
def p₄ (t : ℝ) := (3 * t - 2) * (3 * t - 11)
def p₅ (t : ℝ) := (3 * t - 1) * (9 * t ^ 3 - 75 * t ^ 2 + 197 * t - 154)
def p₆ (t : ℝ) := (3 * t - 1) * (3 * t - 4) * (t - 4) ^ 2

def e₁ (t : ℝ) := (19 * t - 26) / (3 * t - 4)
def e₂ (t : ℝ) := error t 2 (p₂ t) 0
def e₃ (t : ℝ) := error t 3 (p₃ t) (-5)
def e₄ (t : ℝ) := error t 4 (p₄ t) 0
def e₅ (t : ℝ) := error t 5 (p₅ t) 3
def e₆ (t : ℝ) := error t 6 (p₆ t) 1

private theorem coefficients {t : ℝ} (ht : 10 ≤ t) :
    6 ≤ e₁ t ∧ e₁ t ≤ 7 ∧ |e₂ t| ≤ 20 ∧ |e₃ t| ≤ 20 ∧
      |e₄ t| ≤ 20 ∧ |e₅ t| ≤ 20 ∧ |e₆ t| ≤ 20 := by
  have h : 0 < 3 * t - 4 := by linarith
  refine ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [e₂, e₃, e₄, e₅, e₆, p₂, p₃, p₄, p₅, p₆, error]
    rw [abs_le]
    refine ⟨(le_div_iff₀ ?_).2 ?_, (div_le_iff₀ ?_).2 ?_⟩
  all_goals try exact mul_pos (mul_pos h (by linarith)) (by linarith)
  all_goals
    obtain ⟨s, hs, rfl⟩ := le_iff_exists_nonneg_add.mp ht
    apply sub_nonneg.mp
    ring_nf
    positivity

def ratio (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n + 1) / a n

def q (a : ℕ → ℝ) (n : ℕ) := n * ratio a (n - 1) / ((n : ℝ) - 1)

/-- Previous b values relative to b(n−1). -/
def lag (a : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => lag a n i / q a (n - (i + 1))

/-- The normalized form of Heinz's recurrence, needed only from n = 10. -/
def Step (a : ℕ → ℝ) (n : ℕ) : Prop :=
  weight n * (q a n - 30 + 5 * lag a n 2 - 3 * lag a n 4 - lag a n 5) =
    e₁ n + e₂ n * lag a n 1 + e₃ n * lag a n 2 + e₄ n * lag a n 3 +
      e₅ n * lag a n 4 + e₆ n * lag a n 5

def seed : ℕ → ℝ
  | 0 => 1
  | 1 => 7
  | 2 => 116
  | 3 => 2397
  | 4 => 54845
  | 5 => 1329644
  | 6 => 33464881
  | 7 => 864627351
  | 8 => 22776683200
  | _ => 609024723535

structure Data (a : ℕ → ℝ) : Prop where
  init : ∀ n, n < 10 → a n = seed n
  step : ∀ n, 10 ≤ n → Step a n

variable {a : ℕ → ℝ} {n : ℕ}

def Box (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : Prop :=
  0 ≤ q a n - x ∧ weight n * (q a n - x) ≤ 12

private theorem near (hx : Root x) (hn : 10 ≤ n)
    (ih : ∀ k < n, 2 ≤ k → Box a x k) (i : ℕ) (hi : i ≤ 5) :
    0 ≤ lag a n i ∧ lag a n i ≤ (1 / x) ^ i ∧
    weight n * ((1 / x) ^ i - lag a n i) ≤ 1 / 8 := by
  have xpos : 0 < x := by linarith [hx.large]
  have vs : 1 / x ≤ 1 / 29 := by gcongr; exact hx.large
  induction i with
  | zero => norm_num [lag]
  | succ i prev =>
    obtain ⟨hl, hu, he⟩ := prev (by omega)
    let k := n - (i + 1)
    have hk : 5 ≤ k := by unfold k; omega
    obtain ⟨h₁, h₂⟩ := ih k (by unfold k; omega) (by omega)
    have hq : x ≤ q a k := sub_nonneg.mp h₁
    have hp := xpos.trans_le hq
    have hw : weight n ≤ 5 * weight k := by
      have hk' : 5 ≤ (k : ℝ) := by exact_mod_cast hk
      have hn' : (n : ℝ) ≤ k + 5 := by exact_mod_cast (show n ≤ k + 5 by unfold k; omega)
      have hn'' : 10 ≤ (n : ℝ) := by exact_mod_cast hn
      unfold weight
      calc
        _ ≤ ((k : ℝ) + 5) * (k + 5 - 1) := by gcongr; linarith
        _ ≤ _ := by nlinarith [sq_nonneg ((k : ℝ) - 5)]
    have hd : weight n * (q a k - x) ≤ 60 :=
      (mul_le_mul_of_nonneg_right hw h₁).trans (by linarith)
    have vm : (1 / x) ^ (i + 1) ≤ 1 / 29 := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (show 1 / x ≤ 1 by linarith))).trans vs
    rw [lag]
    refine ⟨div_nonneg hl hp.le, (div_le_iff₀ hp).2 ?_, ?_⟩
    · calc
        _ ≤ (1 / x) ^ i := hu
        _ = (1 / x) ^ (i + 1) * x := by rw [pow_succ]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    · apply le_of_mul_le_mul_right _ hp
      have heq : (1 / x) ^ (i + 1) * x = (1 / x) ^ i := by rw [pow_succ]; field_simp
      have hh := mul_le_mul vm hd (by
        have : 10 ≤ (n : ℝ) := by exact_mod_cast hn
        exact mul_nonneg (by unfold weight; exact mul_nonneg (by positivity) (by linarith)) h₁)
        (by norm_num)
      change weight n * (_ - lag a n i / q a k) * q a k ≤ _
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hp.ne']
      linear_combination he + hh + weight n * heq + (1 / 8) * hq + (1 / 8) * hx.large

private theorem advance (hx : Root x) (hn : 10 ≤ n)
    (step : Step a n) (ih : ∀ k < n, 2 ≤ k → Box a x k) : Box a x n := by
  have nt : 10 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : 0 < weight n := mul_pos (by positivity) (by linarith)
  have xpos : 0 < x := by linarith [hx.large]
  have vs : 1 / x ≤ 1 / 29 := by gcongr; exact hx.large
  have small (i : ℕ) (hi : i ≤ 5) :
      |weight n * ((1 / x) ^ i - lag a n i)| ≤ 1 / 8 := by
    obtain ⟨_, hu, he⟩ := near hx hn ih i hi
    rw [abs_of_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hu))]
    exact he
  have coef (c : ℝ) (hc : |c| ≤ 20) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) :
      |c * lag a n i| ≤ 20 * (1 / 29) := by
    obtain ⟨hl, hu, _⟩ := near hx hn ih i hi
    rw [abs_mul, abs_of_nonneg hl]
    refine mul_le_mul hc (hu.trans ?_) hl (by norm_num)
    exact (pow_le_of_le_one (by positivity) (by linarith : 1 / x ≤ 1) (show i ≠ 0 by omega)).trans vs
  obtain ⟨h₁, h₁', h₂, h₃, h₄, h₅, h₆⟩ := coefficients nt
  have hfix := congrArg (weight n * ·) hx.fixed
  unfold Step at step
  have limits : 0 ≤ weight n * (q a n - x) ∧ weight n * (q a n - x) ≤ 12 := by
    have hA := abs_le.mp (coef _ h₂ 1 (by decide) (by decide))
    have hB := abs_le.mp (coef _ h₃ 2 (by decide) (by decide))
    have hC := abs_le.mp (coef _ h₄ 3 (by decide) (by decide))
    have hD := abs_le.mp (coef _ h₅ 4 (by decide) (by decide))
    have hE := abs_le.mp (coef _ h₆ 5 (by decide) (by decide))
    have t₂ := abs_le.mp (small 2 (by decide))
    have t₄ := abs_le.mp (small 4 (by decide))
    have t₅ := abs_le.mp (small 5 (by decide))
    constructor <;> linarith only [hfix, step, h₁, h₁', hA, hB, hC, hD, hE, t₂, t₄, t₅]
  exact ⟨nonneg_of_mul_nonneg_right limits.1 hw, limits.2⟩

theorem enclosure (ha : Data a) (hx : Root x) (hn : 2 ≤ n) : Box a x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 10 ≤ n
    · exact advance hx ht (ha.step n ht) ih
    have h₁ := ha.init n (by omega)
    have h₂ := ha.init (n - 1) (by omega)
    unfold Box q ratio weight
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega), h₁, h₂]
    have hn' : n ≤ 9 := by omega
    interval_cases n <;> norm_num [seed] <;> constructor <;> linarith [hx.1, hx.2.1]

/-- A uniform second-order bound for the original, unscaled ratios. -/
theorem estimate (ha : Data a) (hx : Root x) (hn : 1 ≤ n) :
    0 ≤ (n + 1 : ℝ) * ratio a n - n * x ∧
    (n + 1 : ℝ) * ((n + 1 : ℝ) * ratio a n - n * x) ≤ 12 := by
  have hb := enclosure ha hx (show 2 ≤ n + 1 by omega)
  simp only [Box, q, weight, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Nat.add_sub_cancel] at hb
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · linarith [(le_div_iff₀ hp).mp (sub_nonneg.mp hb.1)]
  · convert hb.2 using 1
    field_simp

theorem increasing (ha : Data a) : StrictMono (ratio a) := by
  obtain ⟨x, hx⟩ := root_exists
  refine strictMono_nat_of_lt_succ fun n => ?_
  by_cases hn : n = 0
  · subst n
    norm_num [ratio, ha.init 0 (by decide), ha.init 1 (by decide), ha.init 2 (by decide), seed]
  have hi := estimate ha hx (show 1 ≤ n by omega)
  have hj := (estimate ha hx (show 1 ≤ n + 1 by omega)).1
  push_cast at hj
  have he := mul_le_mul_of_nonneg_right hi.1 (Nat.cast_nonneg (α := ℝ) n)
  have hh := mul_nonneg hj (show (0 : ℝ) ≤ n + 1 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n + 1 : ℝ) * (n + 1 + 1) by positivity)
  linarith [hi.2, hx.large]

theorem limit (ha : Data a) (hx : Root x) : Tendsto (ratio a) atTop (𝓝 x) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop x
  have lower := (tendsto_const_nhds (x := x)).sub ht
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    apply sub_le_comm.mp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [(estimate ha hx hn).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hl, hu⟩ := estimate ha hx hn
    apply le_of_mul_le_mul_left _ (show 0 < (n + 1 : ℝ) by positivity)
    linarith [mul_nonneg (Nat.cast_nonneg n) hl, hx.large]

theorem wang (ha : Data a) :
    StrictMono (ratio a) ∧ ∃ x, Root x ∧ Tendsto (ratio a) atTop (𝓝 x) :=
  ⟨increasing ha, root_exists.imp fun _ hx => ⟨hx, limit ha hx⟩⟩

/-- The original signed six-term recurrence. -/
def Heinz (a : ℕ → ℝ) (n : ℕ) : Prop :=
  (3 * n - 4 : ℝ) * (3 * n - 7) * (n : ℝ) ^ 2 * a n =
    p₁ n * a (n - 1) + p₂ n * a (n - 2) + p₃ n * a (n - 3) +
    p₄ n * a (n - 4) + p₅ n * a (n - 5) + p₆ n * a (n - 6)

private theorem telescope (hp : ∀ k, 0 < a k) (hn : 10 ≤ n) (i : ℕ) (hi : i ≤ 5) :
    lag a n i = ((n : ℝ) - (i + 1)) * a (n - (i + 1)) / (((n : ℝ) - 1) * a (n - 1)) := by
  have h : 10 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  induction i with
  | zero =>
    simp only [lag, Nat.cast_zero, zero_add]
    exact (div_self (mul_pos hn1 (hp _)).ne').symm
  | succ i ih =>
    have hni : i + 1 ≤ n := by omega
    have hx : (i : ℝ) + 1 ≤ 5 := by exact_mod_cast hi
    have hy : 0 < (n : ℝ) - (i + 1) := by linarith
    have hz : 0 < (n : ℝ) - (i + 1) - 1 := by linarith
    rw [lag, ih (by omega), q, ratio, Nat.sub_add_cancel (by omega), Nat.sub_sub,
      Nat.cast_sub hni, Nat.cast_add, Nat.cast_one]
    have h₁ := hp (n - 1)
    have h₂ := hp (n - (i + 1))
    have h₃ := hp (n - (i + 1 + 1))
    field_simp
    ring

private def scale (a : ℕ → ℝ) (n : ℕ) :=
  (3 * n - 4 : ℝ) * (3 * n - 7) * a (n - 1)

private theorem term (hp : ∀ k, 0 < a k) (hn : 10 ≤ n) (i : ℕ) (hi : i ≤ 5) (p d : ℝ) :
    scale a n * (weight n * d + error n (i + 1) p d) * lag a n i =
      p * a (n - (i + 1)) := by
  rw [telescope hp hn i hi]
  have h : 10 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ 5 := by exact_mod_cast hi
  have h₁ : 0 < (n : ℝ) - 1 := by linarith
  have h₂ : 0 < 3 * (n : ℝ) - 4 := by linarith
  have h₃ : 0 < 3 * (n : ℝ) - 7 := by linarith
  have h₄ : 0 < (n : ℝ) - (i + 1) := by linarith
  have h₅ := hp (n - 1)
  unfold scale weight error
  field_simp
  ring

theorem normalize (hp : ∀ k, 0 < a k) (hn : 10 ≤ n) (hc : Heinz a n) : Step a n := by
  have h : 10 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 < (n : ℝ) - 1 := by linarith
  have h₂ : 0 < 3 * (n : ℝ) - 4 := by linarith
  have h₃ : 0 < 3 * (n : ℝ) - 7 := by linarith
  have h₄ := hp (n - 1)
  have hs : 0 < scale a n := mul_pos (mul_pos h₂ h₃) h₄
  have lead : scale a n * weight n * q a n =
      (3 * n - 4 : ℝ) * (3 * n - 7) * (n : ℝ) ^ 2 * a n := by
    unfold scale weight q ratio
    rw [Nat.sub_add_cancel (by omega)]
    field_simp
  have corr : error n 1 (p₁ n) 30 = e₁ n := by
    unfold error p₁ e₁
    rw [div_eq_div_iff (mul_pos (mul_pos h₂ h₃) h₁).ne' h₂.ne']
    ring
  have t₁ := term hp hn 0 (by decide) (p₁ n) 30
  simp only [Nat.cast_zero, zero_add, lag, corr] at t₁
  have t₂ := term hp hn 1 (by decide) (p₂ n) 0
  have t₃ := term hp hn 2 (by decide) (p₃ n) (-5)
  have t₄ := term hp hn 3 (by decide) (p₄ n) 0
  have t₅ := term hp hn 4 (by decide) (p₅ n) 3
  have t₆ := term hp hn 5 (by decide) (p₆ n) 1
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at t₂ t₃ t₄ t₅ t₆
  unfold Step e₂ e₃ e₄ e₅ e₆
  apply mul_left_cancel₀ hs.ne'
  unfold Heinz at hc
  linear_combination lead + hc - t₁ - t₂ - t₃ - t₄ - t₅ - t₆

/-- Wang's observation, with strict increase and a bracket for the limit. -/
theorem path_ratios (hp : ∀ k, 0 < a k) (init : ∀ n, n < 10 → a n = seed n)
    (recurrence : ∀ n, 6 ≤ n → Heinz a n) :
    StrictMono (ratio a) ∧ ∃ x, Root x ∧ Tendsto (ratio a) atTop (𝓝 x) :=
  wang ⟨init, fun n hn => normalize hp hn (recurrence n (by omega))⟩

end PathRatio
