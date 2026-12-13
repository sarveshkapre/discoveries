module

public import Bits24
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Equiprobable bins in the real unit interval and directed shift cuts. -/
namespace NestedCut
open MeasureTheory Finset
noncomputable section

def oneZero (a b : Bool) : ℤ := if a = true ∧ b = false then 1 else 0

def directed (f : Rule) (q : ℕ) : ℤ :=
  ∑ w ∈ range q, ∑ x ∈ range q, ∑ y ∈ range q, ∑ z ∈ range q, oneZero (f w x y) (f x y z)

lemma directed_twice (f : Rule) (q : ℕ) : 2 * directed f q = literal f q := by
  have he (a b : Bool) :
      2 * oneZero a b = (if a ≠ b then (1:ℤ) else 0) + bit a - bit b := by
    cases a <;> cases b <;> decide
  have rotate (g : ℕ → ℕ → ℕ → ℕ → ℤ) :
      (∑ w ∈ range q, ∑ x ∈ range q, ∑ y ∈ range q, ∑ z ∈ range q, g w x y z) =
      ∑ x ∈ range q, ∑ y ∈ range q, ∑ w ∈ range q, ∑ z ∈ range q, g w x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have cancel :
      (∑ w ∈ range q, ∑ x ∈ range q, ∑ y ∈ range q, ∑ _z ∈ range q, bit (f w x y)) =
      ∑ _w ∈ range q, ∑ x ∈ range q, ∑ y ∈ range q, ∑ z ∈ range q, bit (f x y z) := by
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  unfold directed literal
  simp only [mul_sum, he, sum_sub_distrib, sum_add_distrib]
  rw [cancel, add_sub_cancel_right]
  exact rotate (fun w x y z => if f w x y ≠ f x y z then 1 else 0)

def binOf (q : ℕ) (x : ℝ) : ℕ := ⌊x * q⌋₊

lemma bin_integral {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, g (binOf q x)) = (∑ i ∈ range q, g i) / q := by
  let a : ℕ → ℝ := fun i => i / (q:ℝ)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have le (i : ℕ) : a i ≤ a (i+1) := by
    unfold a
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hq'.le
  have agree (i : ℕ) :
      Set.EqOn (fun x => g (binOf q x)) (fun _ => g i) (Set.Ico (a i) (a (i+1))) := by
    intro x hx
    obtain ⟨lo,hi⟩ := hx
    have lo' : (i:ℝ) ≤ x*q := (div_le_iff₀ hq').mp lo
    have hi' : x*q < (i:ℝ)+1 := by
      simpa using (lt_div_iff₀ hq').mp (show x < (↑(i+1 : ℕ):ℝ)/q from hi)
    exact congrArg g ((Nat.floor_eq_iff ((Nat.cast_nonneg i).trans lo')).mpr ⟨lo',hi'⟩)
  have int (i : ℕ) (_ : i < q) :
      IntervalIntegrable (fun x => g (binOf q x)) volume (a i) (a (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (le i)]
    have hh : IntervalIntegrable (fun _ => g i) volume (a i) (a (i+1)) := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (le i)] at hh
    exact hh.congr_fun (agree i).symm measurableSet_Ico
  have hs := intervalIntegral.sum_integral_adjacent_intervals int
  rw [show a 0 = 0 by simp [a], show a q = 1 by exact div_self (ne_of_gt hq')] at hs
  rw [← hs, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (le i), ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (agree i), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le i), intervalIntegral.integral_const, smul_eq_mul]
  unfold a
  push_cast
  ring

abbrev RealRule := ℝ → ℝ → ℝ → Bool

def liftRule (f : Rule) (q : ℕ) : RealRule :=
  fun x y z => f (binOf q x) (binOf q y) (binOf q z)

def BorelRule (F : RealRule) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)

theorem lift_borel (f : Rule) (q : ℕ) : BorelRule (liftRule f q) := by
  have h : Measurable (binOf q) := (measurable_id.mul_const (q:ℝ)).nat_floor
  exact (measurable_of_countable (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2)).comp
    ((h.comp measurable_fst).prodMk ((h.comp measurable_snd.fst).prodMk (h.comp measurable_snd.snd)))

def prob (F : RealRule) : ℝ :=
  ∫ w in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (oneZero (F w x y) (F x y z) : ℝ)

lemma lift_value (f : Rule) {q : ℕ} (hq : 0 < q) :
    prob (liftRule f q) = (directed f q : ℝ) / (q:ℝ)^4 := by
  let A := fun w x y z => (oneZero (f w x y) (f x y z) : ℝ)
  let h := fun w x y => (∑ z ∈ range q, A w x y z) / q
  let k := fun w x => (∑ y ∈ range q, h w x y) / q
  let r := fun w => (∑ x ∈ range q, k w x) / q
  have hz (w x y : ℕ) : (∫ z in (0:ℝ)..1, A w x y (binOf q z)) = h w x y :=
    bin_integral hq (A w x y)
  have hy (w x : ℕ) : (∫ y in (0:ℝ)..1, h w x (binOf q y)) = k w x :=
    bin_integral hq (h w x)
  have hx (w : ℕ) : (∫ x in (0:ℝ)..1, k w (binOf q x)) = r w :=
    bin_integral hq (k w)
  change (∫ w in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    A (binOf q w) (binOf q x) (binOf q y) (binOf q z)) = _
  simp only [hz, hy, hx, bin_integral hq r]
  simp only [r, k, h, A, directed, Int.cast_sum, ← Finset.sum_div]
  ring

end
end NestedCut
