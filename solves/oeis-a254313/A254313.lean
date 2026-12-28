import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first decimal prefix missed by triangular numbers of a given length

The two formulas conjectured by Jon E. Schoenfield in A254313.
A prefix is tested by a half - open integer interval. In particular a
triangular number exactly on a boundary belongs to the interval on its right.
-/

namespace TriangularPrefix

variable {n k s m i j r b t : ℕ}

def tri (r : ℕ) := r * (r + 1) / 2

def Begins (n k : ℕ) : Prop :=
  ∃ r j, 10^(n - 1) ≤ tri r ∧ tri r < 10^n ∧
    k * 10^j ≤ tri r ∧ tri r < (k + 1) * 10^j

def First (n k : ℕ) : Prop :=
  0 < k ∧ ¬ Begins n k ∧ ∀ x, 0 < x → x < k → Begins n x

private theorem twice (r : ℕ) : 2 * tri r = r * (r + 1) := by
  unfold tri
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd r with h|h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _

private theorem succ (r : ℕ) : tri (r + 1) = tri r + (r + 1) := by
  nlinarith only [twice r, twice (r + 1)]

private theorem mono : Monotone tri := monotone_nat_of_le_succ fun r => by rw [succ]; omega

private theorem cross (x : ℕ) (hx : 0 < x) : ∃ r, tri r < x ∧ x ≤ tri (r + 1) := by
  have ex : ∃ i, x ≤ tri i := ⟨2 * x, by nlinarith [twice (2 * x)]⟩
  have h := Nat.find_spec ex
  have hl : ∀ r < Nat.find ex, tri r < x := fun i e => lt_of_not_ge (Nat.find_min ex e)
  cases eq : Nat.find ex with
  | zero => rw [eq] at h; simp [tri] at h; omega
  | succ i => rw [eq] at h hl; exact ⟨i, hl i (by omega), h⟩

/-- An interval at least as wide as the crossing gap cannot be missed. -/
private theorem wide {x w : ℕ} (hx : 0 < x) (hw : x ≤ tri w) :
    ∃ i, x ≤ tri i ∧ tri i < x + w := by
  obtain ⟨r, hr, hs⟩ := cross x hx
  have lt : r < w := by
    by_contra! e
    exact hr.not_ge (hw.trans (mono e))
  exact ⟨r + 1, hs, by rw [succ]; omega⟩

private theorem miss {x w : ℕ} (h : tri r < x) (h' : x + w ≤ tri (r + 1)) :
    ¬ ∃ i, x ≤ tri i ∧ tri i < x + w := by
  rintro ⟨i, hi, hl⟩
  rcases le_or_gt i r with e|e
  · exact h.not_ge (hi.trans (mono e))
  · exact hl.not_ge (h'.trans (mono e))

/-! ### Decimal lengths -/

private theorem slot (hl : 10^s ≤ k) (hu : k < 10^(s + 1)) (m : ℕ) :
    Begins (s + 1 + m) k ↔ ∃ i, k * 10^m ≤ tri i ∧ tri i < k * 10^m + 10^m := by
  constructor
  · rintro ⟨r, j, hlo, hhi, ha, hb⟩
    have e : j = m := by
      rcases lt_trichotomy j m with h|h|h
      · have le := Nat.mul_le_mul_right (10^j) (show k + 1 ≤ 10^(s + 1) from hu)
        rw [← pow_add] at le
        have := Nat.pow_le_pow_right (by decide : 0 < 10)
          (show s + 1 + j ≤ s + 1 + m - 1 by omega)
        omega
      · exact h
      · have le := Nat.mul_le_mul_right (10^j) hl
        rw [← pow_add] at le
        have := Nat.pow_le_pow_right (by decide : 0 < 10) (show s + 1 + m ≤ s + j by omega)
        omega
    subst j
    rw [add_mul, one_mul] at hb
    exact ⟨r, ha, hb⟩
  · rintro ⟨i, ha, hb⟩
    rw [show k * 10^m + 10^m = (k + 1) * 10^m by ring] at hb
    refine ⟨i, m, ?_, ?_, ha, hb⟩
    · rw [show s + 1 + m - 1 = s + m by omega, pow_add]
      exact (Nat.mul_le_mul_right _ hl).trans ha
    · rw [pow_add]
      exact hb.trans_le (Nat.mul_le_mul_right _ hu)

private theorem pad (hk : 0 < k) (hs : k < 10^s) :
    ∃ w, 1 ≤ w ∧ 10^s ≤ k * 10^w ∧ k * 10^w < 10^(s + 1) := by
  have ex : ∃ i, 10^s ≤ k * 10^i :=
    ⟨s, by simpa using Nat.mul_le_mul_right (10^s) hk⟩
  have h := Nat.find_spec ex
  have hw : 0 < Nat.find ex := by
    by_contra! e
    rw [show Nat.find ex = 0 by omega, pow_zero, mul_one] at h
    omega
  refine ⟨Nat.find ex, hw, h, ?_⟩
  have prev := lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
  rw [← Nat.sub_add_cancel hw, pow_succ, ← mul_assoc, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right prev (by decide)

private theorem shorter (hk : 0 < k) (hs : k < 10^s) (hs' : s ≤ m) :
    Begins (s + 1 + m) k := by
  obtain ⟨w, hw, ha, hb⟩ := pad hk hs
  let width := 10^(w + m)
  have lg : 10 * (10^m) ≤ width := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ub : k * width ≤ tri width := by
    have bnd : k * width < 10^(2 * m + 1) := by
      unfold width
      rw [pow_add, ← mul_assoc]
      have le := Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < 10^m)
      rw [← pow_add] at le
      exact le.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 2 * m + 1 = m + m + 1 by omega, pow_succ, pow_add] at bnd
    nlinarith only [bnd, twice width, Nat.mul_le_mul lg lg, Nat.zero_le width,
      Nat.zero_le (10^m * 10^m)]
  obtain ⟨i, hi, hi'⟩ := wide (show 0 < k * width by unfold width; positivity) ub
  rw [show k * width + width = (k + 1) * 10^(w + m) by rw [add_mul, one_mul]] at hi'
  have lo : 10^s * 10^m ≤ k * width := by
    unfold width
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  have up : (k + 1) * 10^(w + m) ≤ 10^(s + 1 + m) := by
    rw [pow_add, ← mul_assoc, pow_add]
    apply Nat.mul_le_mul_right
    have le : w ≤ s + 1 := by
      by_contra! e
      have := Nat.pow_le_pow_right (by decide : 0 < 10) e.le
      have := Nat.mul_le_mul_right (10^w) hk
      omega
    have eq : 10^(s + 1) = 10^(s + 1 - w) * 10^w := by rw [← pow_add, Nat.sub_add_cancel le]
    rw [eq] at hb ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hb)
  exact ⟨i, w + m, by rw [show s + 1 + m - 1 = s + m by omega, pow_add]; exact lo.trans hi,
    hi'.trans_le up, hi, hi'⟩

private theorem first_of (hl : 10^s ≤ k) (hu : k + t < 10^(s + 1)) (hs : s ≤ m)
    (pre : ∀ y, 10^s ≤ y → y < k → y * 10^m ≤ tri (10^m))
    (early : ∀ i < t, ∃ r, (k + i) * 10^m ≤ tri r ∧ tri r < (k + i) * 10^m + 10^m)
    (gap : ∃ r, tri r < (k + t) * 10^m ∧ (k + t) * 10^m + 10^m ≤ tri (r + 1)) :
    First (s + 1 + m) (k + t) := by
  have hp : 0 < 10^s := by positivity
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨r, hr, hr'⟩ := gap
    rw [slot (by omega : 10^s ≤ k + t) hu]
    exact miss hr hr'
  · intro x hx hx'
    by_cases h : x < 10^s
    · exact shorter hx h hs
    rw [slot (by omega : 10^s ≤ x) (by omega : x < 10^(s + 1))]
    rcases lt_or_ge x k with e | e
    · exact wide (by positivity) (pre x (by omega) e)
    simpa [Nat.add_sub_of_le e] using early (x - k) (by omega)

/-! ### Even lengths -/

private theorem rounded (hb : 10 ≤ b) (ht : t = ⌊Real.sqrt (b : ℝ) + 1/2⌋₊) :
    0 < t ∧ 2 * t < b ∧ t * t < b + t ∧ b ≤ t * (t + 1) := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ b)
  have g : (t : ℝ) ≤ Real.sqrt b + 1/2 := ht ▸ Nat.floor_le (by positivity)
  have g' : Real.sqrt b + 1/2 < t + 1 := ht ▸ Nat.lt_floor_add_one _
  have hi : b ≤ t * (t + 1) := by
    have e : (b : ℝ) < t * (t + 1) + 1 := by nlinarith [Real.sqrt_nonneg (b : ℝ)]
    exact Nat.le_of_lt_succ (by exact_mod_cast e)
  have lo : t * t < b + t := by
    by_cases ht0 : t = 0
    · rw [ht0]; omega
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have e : (t : ℝ) * t < b + t := by nlinarith [Real.sqrt_nonneg (b : ℝ)]
    exact_mod_cast e
  refine ⟨?_, ?_, lo, hi⟩
  · by_contra! z
    rw [show t = 0 by omega] at hi
    omega
  · by_contra! e
    nlinarith [show 5 ≤ t by omega]

private theorem even_offset (he : 2 * k = b) (i : ℕ) :
    2 * tri (b + i) = 2 * ((k + i) * b) + b + i * (i + 1) := by
  rw [twice]
  nlinarith only [congrArg (· * b) he]

/-- The first missing prefix for length `2*m`, with nearest-integer rounding. -/
theorem even (m : ℕ) (hm : 1 ≤ m) :
    First (2 * m) (10^m / 2 + ⌊Real.sqrt ((10^m : ℕ) : ℝ) + 1/2⌋₊) := by
  let b := 10^m
  let k := b/2
  let t := ⌊Real.sqrt (b : ℝ) + 1/2⌋₊
  have hpow : b = 10^(m - 1) * 10 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have he : 2 * k = b := by unfold k; omega
  have hb : 10 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) hm
  obtain ⟨ht, hsmall, lo, hi⟩ := rounded (t := t) hb rfl
  have early : ∀ i < t, (k + i) * b ≤ tri (b + i) ∧ tri (b + i) < (k + i) * b + b := by
    intro i hil
    have e := even_offset he i
    constructor
    · omega
    · nlinarith only [lo, e, Nat.mul_le_mul_right t (show i + 1 ≤ t by omega),
        Nat.mul_le_mul_left i hil]
  rw [show 2 * m = m - 1 + 1 + m by omega]
  apply first_of (s := m - 1) (k := k) (t := t) (by omega) (by rw [Nat.sub_add_cancel hm]; omega)
    (by omega)
  · intro y _ hy
    change y * b ≤ tri b
    nlinarith only [twice b, Nat.mul_le_mul_right b hy.le, congrArg (· * b) he, Nat.zero_le b]
  · exact fun i hi => ⟨_, early i hi⟩
  · refine ⟨b + (t - 1), ?_, ?_⟩
    · have h := (early (t - 1) (by omega)).2
      rw [← add_one_mul, add_assoc, show t - 1 + 1 = t by omega] at h
      exact h
    · rw [add_assoc, Nat.sub_add_cancel ht]
      change (k + t) * b + b ≤ tri (b + t)
      have := even_offset he t
      omega

/-! ### Odd lengths

Write `a` for the real triangular index of `b² - 9/8` and `u = √(1/2)`.
The line `a + j * u` decides which boundary `(b + j) * b` is skipped.
-/

private theorem residue (r : ℕ) : tri r % 9 ≠ 4 ∧ tri r % 9 ≠ 5 := by
  have h := congrArg (· % 9) (twice r)
  change 2 * tri r % 9 = r * (r + 1) % 9 at h
  rw [Nat.mul_mod 2, Nat.mul_mod r, Nat.add_mod r] at h
  have small := Nat.mod_lt r (by decide : 0 < 9)
  generalize r % 9 = z at *
  interval_cases z <;> constructor <;> intro e <;> rw [e] at h <;> contradiction

private theorem power_mod (m : ℕ) : 10^m % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- At the third boundary the two integers left by the real bounds both fail mod 9. -/
private theorem odd_gap (hb : b % 9 = 1) (h : tri r < (b + 3) * b + 2) :
    tri r < (b + 3) * b := by
  have e : (b + 3) * b % 9 = 4 := by rw [Nat.mul_mod, Nat.add_mod, hb]
  have e' : ((b + 3) * b + 1) % 9 = 5 := by rw [Nat.add_mod, e]
  obtain ⟨h1, h2⟩ := residue r
  omega

private theorem root_bounds : (2 : ℝ)/3 < Real.sqrt (1/2) ∧ Real.sqrt (1/2) < 3/4 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)
  constructor <;> nlinarith [Real.sqrt_nonneg (1/2)]

private theorem cut {a u : ℝ} (hu : 2/3 < u ∧ u < 3/4)
    (ht : t = ⌊Int.fract a / (1 - u)⌋₊) :
    t ≤ 3 ∧ (∀ j : ℕ, j ≤ t → (j : ℝ) * (1 - u) ≤ Int.fract a) ∧
    Int.fract a < ((t : ℝ) + 1) * (1 - u) := by
  have hp : 0 < 1 - u := by linarith
  have h := Int.fract_nonneg a
  have le : (t : ℝ) ≤ Int.fract a / (1 - u) := ht ▸ Nat.floor_le (by positivity)
  have lt : Int.fract a / (1 - u) < (t : ℝ) + 1 := ht ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ hp] at le
  refine ⟨?_, fun j hj => le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp.le) le,
    (div_lt_iff₀ hp).mp lt⟩
  by_contra! e
  have : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  nlinarith [Int.fract_lt_one a]

/-- The radical is centered at `b² - 9/8`. The next integer is never triangular. -/
private theorem before_square (hb : b % 5 = 0) (hr : tri r < b * b) : tri r + 2 ≤ b * b := by
  have h := congrArg (· % 5) (twice r)
  change 2 * tri r % 5 = r * (r + 1) % 5 at h
  rw [Nat.mul_mod 2, Nat.mul_mod r, Nat.add_mod r] at h
  have e : b * b % 5 = 0 := by rw [Nat.mul_mod, hb]
  have small := Nat.mod_lt r (by decide : 0 < 5)
  have ne : tri r % 5 ≠ 4 := by
    generalize r % 5 = z at *
    interval_cases z <;> intro he <;> rw [he] at h <;> contradiction
  omega

private theorem odd_index {a : ℝ} (hb : 10 ≤ b) (hr : tri r + 2 ≤ b * b)
    (hr' : b * b ≤ tri (r + 1))
    (ha : a = (Real.sqrt (8 * ((b : ℝ)^2 - 1)) - 1) / 2) :
    0 ≤ a ∧ a * (a + 1) = 2 * ((b : ℝ)^2 - 1) - 1/4 ∧ Int.fract a = a - r := by
  have hb' : (10 : ℝ) ≤ b := by exact_mod_cast hb
  have pos : (0 : ℝ) ≤ 8 * ((b : ℝ)^2 - 1) := by nlinarith
  have rad := Real.sq_sqrt pos
  have ha0 : 0 ≤ a := by nlinarith [Real.sqrt_nonneg (8 * ((b : ℝ)^2 - 1))]
  have eq : a * (a + 1) = 2 * ((b : ℝ)^2 - 1) - 1/4 := by rw [ha]; linear_combination rad / 4
  have lo : (r : ℝ) * (r + 1) + 4 ≤ 2 * ((b : ℝ) * b) := by
    exact_mod_cast (show r * (r + 1) + 4 ≤ 2 * (b * b) by rw [← twice]; omega)
  have hi : 2 * ((b : ℝ) * b) ≤ ((r : ℝ) + 1) * (r + 1 + 1) := by
    exact_mod_cast (show 2 * (b * b) ≤ (r + 1) * (r + 1 + 1) by rw [← twice]; omega)
  have h : ⌊a⌋ = (r : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) r]
  exact ⟨ha0, eq, by rw [Int.fract, h]; simp⟩

private theorem line_bounds {a u : ℝ} (hb : 10 ≤ b) (ha : 0 ≤ a)
    (eq : a * (a + 1) = 2 * ((b : ℝ)^2 - 1) - 1/4) (hu : u = Real.sqrt (1/2)) :
    ∀ j : ℕ, 1 ≤ j →
      let y := a + j * u
      let d := y * (y + 1) - 2 * ((b : ℝ) + j) * b
      (-2) ≤ d ∧ (j ≤ 2 → d < 0) ∧ (j ≤ 3 → d < 4) := by
  have hb' : (10 : ℝ) ≤ b := by exact_mod_cast hb
  have hu' : u^2 = 1/2 := hu ▸ Real.sq_sqrt (by norm_num)
  let z := u * (a + 1/2)
  have hz : z^2 = (b : ℝ)^2 - 1 := by
    unfold z
    rw [mul_pow, hu']
    linarith
  have zp : 0 ≤ z := by unfold z; rw [hu]; positivity
  have zl : (b : ℝ) - 1/8 < z := by nlinarith
  have zh : z < (b : ℝ) := by nlinarith
  intro j h y d
  have hd : d = -9/4 + 2 * (j : ℝ) * (z - b) + (j : ℝ)^2/2 := by
    unfold d y z
    linear_combination eq + (j : ℝ)^2 * hu'
  rw [hd]
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro sm
    have : (j : ℝ) ≤ 2 := by exact_mod_cast sm
    nlinarith
  · intro sm
    have : (j : ℝ) ≤ 3 := by exact_mod_cast sm
    nlinarith

private theorem twice_cast (r j : ℕ) :
    2 * (tri (r + j) : ℝ) = ((r : ℝ) + j) * (r + j + 1) := by exact_mod_cast twice (r + j)

private theorem alignment {a u : ℝ} (hb : 10 ≤ b) (h5 : b % 5 = 0) (h9 : b % 9 = 1)
    (hr : tri r < b * b) (hr' : b * b ≤ tri (r + 1))
    (ha : a = (Real.sqrt (8 * ((b : ℝ)^2 - 1)) - 1) / 2)
    (hu : u = Real.sqrt (1/2)) (ht : t = ⌊Int.fract a / (1 - u)⌋₊) :
    (∀ j ≤ t, tri (r + j) < (b + j) * b) ∧ (b + (t + 1)) * b ≤ tri (r + (t + 1)) := by
  obtain ⟨ha0, eq, hf⟩ := odd_index hb (before_square h5 hr) hr' ha
  obtain ⟨ht3, left, right⟩ := cut (u := u) (hu ▸ root_bounds) ht
  have up : 0 < u := hu ▸ by positivity
  have bound := line_bounds hb ha0 eq hu
  constructor
  · intro j hj
    by_cases h : j = 0
    · simpa [h] using hr
    obtain ⟨_, h2, h3⟩ := bound j (by omega)
    have le : (r : ℝ) + j ≤ a + j * u := by linarith only [left j hj, hf]
    have hy : 2 * (tri (r + j) : ℝ) ≤ (a + j * u) * (a + j * u + 1) := by
      rw [twice_cast]
      exact mul_le_mul le (add_le_add_left le _) (by positivity) (by positivity)
    by_cases sm : j ≤ 2
    · have lt : (tri (r + j) : ℝ) < ((b : ℝ) + j) * b := by linarith only [hy, h2 sm]
      exact_mod_cast lt
    · have lt : (tri (r + j) : ℝ) < ((b : ℝ) + j) * b + 2 := by
        linarith only [hy, h3 (by omega)]
      rw [show j = 3 by omega] at lt ⊢
      apply odd_gap h9
      exact_mod_cast lt
  · let j := t + 1
    have h : a + j * u < (r : ℝ) + j := by
      unfold j
      push_cast
      linarith only [hf, right]
    have hy : (a + j * u) * (a + j * u + 1) < 2 * (tri (r + j) : ℝ) := by
      rw [twice_cast]
      exact mul_lt_mul_of_nonneg_of_pos h (by linarith) (by positivity) (by positivity)
    have lt : ((b : ℝ) + j) * b < (tri (r + j) : ℝ) + 1 := by
      linarith only [hy, (bound j (Nat.succ_pos t)).1]
    have : (b + j) * b < tri (r + j) + 1 := by exact_mod_cast lt
    exact Nat.le_of_lt_succ this

private theorem reach (hr : b ≤ r) (hr' : b * b ≤ tri (r + 1)) (i : ℕ) :
    (b + i) * b ≤ tri (r + (i + 1)) := by
  induction i with
  | zero => simpa using hr'
  | succ i ih =>
    rw [← add_assoc, add_one_mul, ← add_assoc r, succ]
    omega

private theorem one : First 1 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [slot (s := 0) (m := 0) (k := 2) (by decide) (by decide)]
    exact miss (r := 1) (by decide) (by decide)
  · intro x hx hx'
    rw [show x = 1 by omega]
    exact ⟨1, 0, by decide⟩

/-- The odd formula, including the one-digit case where the radical is zero. -/
theorem odd (m : ℕ) :
    First (2 * m + 1) (10^m +
      ⌊Int.fract ((Real.sqrt (8 * ((100 : ℝ)^m - 1)) - 1) / 2) / (1 - Real.sqrt (1/2))⌋₊) := by
  by_cases h : m = 0
  · subst m
    have f : Int.fract ((Real.sqrt (8 * ((100 : ℝ)^0 - 1)) - 1) / 2) = 1/2 := by
      norm_num [Int.fract]
    have t : ⌊(1/2 : ℝ) / (1 - Real.sqrt (1/2))⌋₊ = 1 := by
      have hp : 0 < 1 - Real.sqrt (1/2) := by linarith [root_bounds]
      rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hp, div_lt_iff₀ hp]
      push_cast
      constructor <;> linarith [root_bounds]
    rw [f, t]
    exact one
  let b := 10^m
  let a := (Real.sqrt (8 * ((100 : ℝ)^m - 1)) - 1) / 2
  let t := ⌊Int.fract a / (1 - Real.sqrt (1/2))⌋₊
  have hb : 10 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ m by omega)
  have h5 : b % 5 = 0 := by
    unfold b
    rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ, Nat.mul_mod]; simp
  have ha : a = (Real.sqrt (8 * ((b : ℝ)^2 - 1)) - 1) / 2 := by
    have eq : (b : ℝ)^2 = (100 : ℝ)^m := by
      unfold b
      push_cast
      rw [← pow_mul, mul_comm m, pow_mul]
      norm_num
    rw [eq]
  obtain ⟨r, hr, hr'⟩ := cross (b * b) (by positivity)
  obtain ⟨before, after⟩ := alignment hb h5 (power_mod m) hr hr' ha rfl (rfl : t = _)
  have hrb : b ≤ r := by
    by_contra! e
    have le := hr'.trans (mono (show r + 1 ≤ b from e))
    nlinarith [twice b]
  have ht3 : t ≤ 3 := (cut (a := a) (t := t) root_bounds rfl).1
  rw [show 2 * m + 1 = m + 1 + m by omega]
  apply first_of (s := m) (k := b) (t := t) le_rfl (by rw [pow_succ]; omega) le_rfl
  · exact fun y hy hy' => False.elim (hy'.not_ge hy)
  · intro i hi
    refine ⟨_, reach hrb hr' i, ?_⟩
    rw [← add_one_mul, add_assoc]
    exact before (i + 1) hi
  · refine ⟨r + t, before t le_rfl, ?_⟩
    rw [← add_one_mul, add_assoc, add_assoc]
    exact after

end TriangularPrefix
