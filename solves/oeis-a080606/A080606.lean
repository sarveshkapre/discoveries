import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact failures of the proposed Golomb rounding laws

Benoit Cloitre, OEIS A080606 and A080607. Indexing starts at one.
The sequence is built by its endpoints, and its self-description is proved
before using the endpoints in the finite comparisons.
-/

namespace SpacedGolomb

open scoped goldenRatio

/-- Inclusive right endpoints, latest first. The new block has length
d times one plus the number of previous blocks ending before its index. -/
def ends (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 =>
    let t := ends d i
    (t.headD 0 + d * (t.countP (· ≤ i) + 1)) :: t

def last (d i : ℕ) := (ends d i).headD 0

/-- One-based, with the unused value at index 0 set to d. -/
def term (d n : ℕ) :=
  d * ((ends d (n-1)).countP (· < n) + 1)

theorem next_end (d i : ℕ) : last d (i+1) = last d i + term d (i+1) := by
  simp [last, ends, term]

theorem increasing {d : ℕ} (hd : 0 < d) : StrictMono (last d) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [next_end]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hd (Nat.succ_pos _))

theorem all_ends (d i : ℕ) :
    (ends d i).reverse = (List.range i).map (fun j => last d (j+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    change (last d (i+1) :: ends d i).reverse = _
    rw [List.reverse_cons]

/-- The value d(i+1) occupies a block of exactly a(i+1) copies. -/
theorem block {d i n : ℕ} (hd : 0 < d)
    (lo : last d i < n) (hi : n ≤ last d (i+1)) :
    term d n = d * (i+1) := by
  have hi' : i ≤ last d i := (increasing hd).id_le i
  unfold term
  rw [← List.countP_reverse, all_ends, List.countP_map,
    show n-1 = i + (n-1-i) by omega, List.range_add, List.countP_append]
  congr 2
  have first : ((List.range i).countP
      ((fun e => decide (e < n)) ∘ (fun j => last d (j+1)))) = i := by
    conv_rhs => rw [← List.length_range (n := i)]
    apply List.countP_eq_length.mpr
    intro k hk
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact lt_of_le_of_lt ((increasing hd).monotone (List.mem_range.mp hk)) lo
  rw [first, List.countP_map]
  suffices ((List.range (n-1-i)).countP
      (((fun e => decide (e < n)) ∘ (fun j => last d (j+1))) ∘ (fun x => i+x))) = 0 by
    rw [this, Nat.add_zero]
  apply List.countP_eq_zero.mpr
  intro k _
  simp only [Function.comp_apply, decide_eq_true_eq, not_lt]
  exact le_trans hi ((increasing hd).monotone (by omega))

noncomputable def model (x : ℝ) : ℝ := φ ^ (2 - φ) * x ^ (φ - 1)

/-- Rational bracketing stays on the correct side of both thresholds. -/
theorem golden_bounds : (987 : ℝ)/610 ≤ φ ∧ φ ≤ (610 : ℝ)/377 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have g := Real.sqrt_nonneg 5
  unfold Real.goldenRatio
  constructor <;> nlinarith

noncomputable def mix (z t x : ℝ) := z ^ (1-t) * x ^ t

private lemma mix_mono {z a t b x : ℝ} (hz : 0 < z) (hza : z ≤ a)
    (hx : z ≤ x) (htb : t ≤ b) (hb : b ≤ 1) : mix z t x ≤ mix a b x := by
  have hx' := lt_of_lt_of_le hz hx
  have e (r : ℝ) : mix z r x = z * (x/z)^r := by
    rw [mix, Real.rpow_sub hz, Real.rpow_one, Real.div_rpow hx'.le hz.le]
    ring
  calc
    mix z t x ≤ mix z b x := by
      rw [e, e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        ((one_le_div hz).mpr hx) htb) hz.le
    _ ≤ mix a b x := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hz.le hza (by linarith)) (Real.rpow_nonneg hx'.le _)

theorem enclosure {x : ℝ} (hx : 2 ≤ x) :
    mix (987/610) (377/610) x ≤ model x ∧ model x ≤ mix (610/377) (233/377) x := by
  obtain ⟨h, k⟩ := golden_bounds
  have m : model x = mix φ (φ-1) x := by
    rw [model, mix, show 1 - (φ-1) = 2 - φ by ring]
  rw [m]
  exact ⟨mix_mono (by norm_num) h (by linarith) (by linarith) (by linarith),
    mix_mono (by linarith) k (by linarith) (by linarith) (by norm_num)⟩

private lemma clear_power {a b p x : ℕ} (hb : 0 < b) (hp : p ≤ b) :
    (2 * mix (a/b : ℝ) (p/b) x)^b * (b : ℝ)^(b-p) =
      ((2^b * a^(b-p) * x^p : ℕ) : ℝ) := by
  have h : (0 : ℝ) < b := by exact_mod_cast hb
  rw [mix, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity),
    show (1 - (p : ℝ)/b) * b = ((b-p : ℕ) : ℝ) by
      rw [Nat.cast_sub hp, sub_mul, div_mul_cancel₀ _ h.ne', one_mul],
    div_mul_cancel₀ _ h.ne', Real.rpow_natCast, Real.rpow_natCast, div_pow]
  push_cast
  field_simp

/-- These tests compare twice the real model with an integer, using
only powers of natural numbers. -/
abbrev Above (x c : ℕ) := c^610 * 610^233 < 2^610 * 987^233 * x^377
abbrev Below (x c : ℕ) := 2^377 * 610^144 * x^233 < c^377 * 377^144

theorem above {x c : ℕ} (hx : 2 ≤ x) (h : Above x c) : (c : ℝ) < 2 * model x := by
  have l := (enclosure (x := x) (by exact_mod_cast hx)).1
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 2 by norm_num))
  apply lt_of_pow_lt_pow_left₀ 610 (by unfold mix; positivity)
  apply lt_of_mul_lt_mul_right _ (show (0 : ℝ) ≤ 610^233 by positivity)
  have eq := clear_power (a := 987) (b := 610) (p := 377) (x := x) (by decide) (by decide)
  simp only [Nat.cast_ofNat, Nat.reduceSub] at eq
  rw [eq]
  exact_mod_cast h

theorem below {x c : ℕ} (hx : 2 ≤ x) (h : Below x c) : 2 * model x < c := by
  have l := (enclosure (x := x) (by exact_mod_cast hx)).2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 2 by norm_num)) ?_
  apply lt_of_pow_lt_pow_left₀ 377 (by positivity)
  apply lt_of_mul_lt_mul_right _ (show (0 : ℝ) ≤ 377^144 by positivity)
  have eq := clear_power (a := 610) (b := 377) (p := 233) (x := x) (by decide) (by decide)
  simp only [Nat.cast_ofNat, Nat.reduceSub] at eq
  rw [eq]
  exact_mod_cast h

/-- The symmetric form with radius d-1 has a=b=d-1. Allow
corrections between -b and +a so the printed asymmetric list is covered. -/
def Allowed (d a b n r : ℕ) : Prop :=
  term d n ≤ r + a ∧ r ≤ term d n + b

def Nearest (d n r : ℕ) : Prop :=
  2 * (r : ℝ) ≤ 2 * model (d*n : ℕ) + 1 ∧ 2 * model (d*n : ℕ) ≤ 2 * (r : ℝ) + 1

theorem nearest_exists (d n : ℕ) : ∃ r, Nearest d n r := by
  let x := model (d*n : ℕ)
  have hx : 0 ≤ x := by
    unfold x model
    have : 0 < φ := by linarith [golden_bounds.1]
    positivity
  refine ⟨⌊x + 1/2⌋₊, ?_⟩
  change 2 * (⌊x + 1/2⌋₊ : ℝ) ≤ 2 * x + 1 ∧ 2 * x ≤ 2 * (⌊x + 1/2⌋₊ : ℝ) + 1
  have h := Nat.floor_le (show 0 ≤ x + 1/2 by linarith)
  have g := Nat.lt_floor_add_one (x + 1/2)
  constructor <;> linarith

def FirstFailure (d a b m : ℕ) : Prop :=
  (∀ n, 0 < n → n < m → ∀ r, Nearest d n r → Allowed d a b n r) ∧
  ∀ r, Nearest d m r → ¬ Allowed d a b m r

private lemma locate {d n i : ℕ} (hn : 0 < n) (h : n ≤ last d (i+1)) :
    ∃ j, j ≤ i ∧ last d j < n ∧ n ≤ last d (j+1) := by
  induction i with
  | zero => exact ⟨0, le_rfl, hn, h⟩
  | succ i ih =>
    by_cases e : n ≤ last d (i+1)
    · obtain ⟨j, hj, hr⟩ := ih e
      exact ⟨j, by omega, hr⟩
    · exact ⟨i+1, le_rfl, by omega, h⟩

/-- One pair of integer tests per block, including a final truncated block. -/
private abbrev Safe (d a b m i : ℕ) :=
  Above (d * (last d i + 1)) (2 * (d * (i+1)) - (2*a+1)) ∧
  Below (d * min m (last d (i+1))) (2 * (d * (i+1)) + (2*b+1))

private abbrev Certificate (d a b m i : ℕ) :=
  last d i < m ∧ m ≤ last d (i+1) ∧
  (Below (d*m) (2 * (d * (i+1)) - (2*a+1)) ∨
   Above (d*m) (2 * (d * (i+1)) + (2*b+1))) ∧
  ∀ j : Fin (i+1), last d j < m-1 → Safe d a b (m-1) j

set_option maxRecDepth 4096 in
private theorem even_check : Certificate 2 1 1 665 51 := by decide +kernel

private theorem triple_check : Certificate 3 2 2 155 16 := by decide +kernel

private theorem printed_check : Certificate 3 1 2 10 3 := by decide +kernel

private theorem model_mono {x y : ℕ} (h : x ≤ y) :
    2 * model x ≤ 2 * model y := by
  have hφ : 1 ≤ φ := by linarith [golden_bounds.1]
  unfold model
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by linarith))
    (Real.rpow_nonneg (by linarith) _)) (by norm_num)

private lemma valid_step {d a b n r : ℕ} (hr : Nearest d n r)
    (lo : ((2*term d n-(2*a+1) : ℕ) : ℝ) < 2 * model (d*n : ℕ))
    (hi : 2 * model (d*n : ℕ) < ((2*term d n+(2*b+1) : ℕ) : ℝ)) : Allowed d a b n r := by
  obtain ⟨l, h⟩ := hr
  have l' : 2*term d n-(2*a+1) < 2*r+1 := by
    exact_mod_cast lo.trans_le h
  have h' : 2*r < 2*term d n+(2*b+1)+1 := by
    exact_mod_cast l.trans_lt (add_lt_add_left hi 1)
  unfold Allowed
  omega

theorem failure {d a b n r : ℕ} (hr : Nearest d n r)
    (bad : 2 * model (d*n : ℕ) < ((2*term d n-(2*a+1) : ℕ) : ℝ) ∨
      ((2*term d n+(2*b+1) : ℕ) : ℝ) < 2 * model (d*n : ℕ)) : ¬ Allowed d a b n r := by
  obtain ⟨l, h⟩ := hr
  rcases bad with lo | hi
  · have h' : 2*r < 2*term d n-(2*a+1)+1 := by
      exact_mod_cast l.trans_lt (add_lt_add_left lo 1)
    have hp : 0 < 2*term d n-(2*a+1) := by
      have hφ : 0 < φ := by linarith [golden_bounds.1]
      exact_mod_cast lt_of_le_of_lt (show (0 : ℝ) ≤ 2 * model (d*n : ℕ) by
        unfold model; positivity) lo
    unfold Allowed
    omega
  · have h' : 2*term d n+(2*b+1) < 2*r+1 := by exact_mod_cast hi.trans_le h
    unfold Allowed
    omega

set_option exponentiation.threshold 640 in
private theorem sound {d a b m i : ℕ} (hd : 2 ≤ d) (cert : Certificate d a b m i) :
    FirstFailure d a b m := by
  obtain ⟨h₁, h₂, bad, safe⟩ := cert
  have hd' : 0 < d := by omega
  have hx (k : ℕ) (hk : 0 < k) : 2 ≤ d*k := hd.trans (Nat.le_mul_of_pos_right d hk)
  constructor
  · intro n hn hnm r hr
    obtain ⟨j, hj, ha, hb⟩ := locate hn (hnm.le.trans h₂)
    have e := block hd' ha hb
    have hc : Safe d a b (m-1) j :=
      safe ⟨j, Nat.lt_succ_of_le hj⟩ (show last d j < m-1 by omega)
    refine valid_step hr ?_ ?_ <;> rw [e]
    · exact (above (hx _ (by omega)) hc.1).trans_le
        (model_mono (Nat.mul_le_mul_left d ha))
    · exact lt_of_le_of_lt (model_mono (Nat.mul_le_mul_left d
        (show n ≤ min (m-1) (last d (j+1)) by omega))) (below (hx _ (by omega)) hc.2)
  · intro r hr
    apply failure hr
    rw [block hd' h₁ h₂]
    exact bad.imp (below (hx m (by omega))) (above (hx m (by omega)))

theorem even_first : FirstFailure 2 1 1 665 := sound (by decide) even_check

theorem triple_first : FirstFailure 3 2 2 155 := sound (by decide) triple_check

theorem printed_first : FirstFailure 3 1 2 10 := sound (by decide) printed_check

/-- First failures for the same symmetric rule at spacings 4 to 7. -/
theorem small_steps :
    FirstFailure 4 3 3 17 ∧ FirstFailure 5 4 4 26 ∧
    FirstFailure 6 5 5 31 ∧ FirstFailure 7 6 6 43 :=
  ⟨sound (i := 4) (by decide) (by decide +kernel),
   sound (i := 5) (by decide) (by decide +kernel),
   sound (i := 5) (by decide) (by decide +kernel),
   sound (i := 6) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 640 in
private lemma large_power {d : ℕ} (hd : 8 ≤ d) :
    Above (d*d) (2*d+(2*(d-1)+1)) := by
  by_cases h : d = 8
  · subst d
    decide +kernel
  have e : (2 : ℕ)^610 * 610^233 < 987^233 * d^144 := by
    have base : (2 : ℕ)^610 * 610^233 < 987^233 * 9^144 := by decide +kernel
    exact base.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  calc
    _ ≤ (4*d)^610 * 610^233 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2^610*d^610) * (2^610 * 610^233) := by
      rw [show 4 = 2*2 from rfl, mul_pow, mul_pow]
      rw [mul_right_comm (2^610) (2^610) (d^610), mul_assoc (2^610*d^610)]
    _ < (2^610*d^610) * (987^233 * d^144) :=
      Nat.mul_lt_mul_of_pos_left e (Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (by omega)))
    _ = _ := by
      rw [← sq, ← pow_mul, show 2*377 = 610+144 from rfl, pow_add]
      ac_rfl

/-- From spacing eight on, the last position in the first run already fails. -/
theorem first_block {d : ℕ} (hd : 8 ≤ d) (r : ℕ) (hr : Nearest d d r) :
    ¬ Allowed d (d-1) (d-1) d r := by
  apply failure hr
  right
  have e : last d 1 = d := by simp [last, ends]
  have w : term d d = d := by
    simpa using block (d := d) (n := d) (i := 0) (by omega)
      (show 0 < d by omega) e.ge
  rw [w]
  exact above ((show 2 ≤ d by omega).trans (Nat.le_mul_of_pos_right d (by omega)))
    (large_power hd)

end SpacedGolomb
