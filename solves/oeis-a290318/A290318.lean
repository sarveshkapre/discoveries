import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Prime witnesses against the row denominator formula in A290318

Reduce the scaled integrals of rising and falling factorials modulo p.
The chosen degree leaves just three coefficients in the residue sum.
-/

noncomputable section

namespace CauchyRows

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Reduction of a rational with a denominator prime to p, using any
representative. We apply this to p times an integral. -/
private def Reduces (q : ℚ) (v : ZMod p) : Prop :=
  ∃ (a : ℤ) (b : ℕ), (b : ZMod p) ≠ 0 ∧ q * b = a ∧ v * b = a

private lemma Reduces.add {q r : ℚ} {u v : ZMod p} (h : Reduces q u) (h' : Reduces r v) :
    Reduces (q + r) (u + v) := by
  obtain ⟨a, b, hb, hq, hu⟩ := h
  obtain ⟨c, d, hd, hr, hv⟩ := h'
  refine ⟨a * d + c * b, b * d, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_ne_zero hb hd
  · push_cast
    rw [← hq, ← hr]
    ring
  · push_cast
    rw [← hu, ← hv]
    ring

private lemma Reduces.sum {f : ℕ → ℚ} {g : ℕ → ZMod p} (s : Finset ℕ)
    (h : ∀ i ∈ s, Reduces (f i) (g i)) : Reduces (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma Reduces.denom {q : ℚ} {v : ZMod p} (h : Reduces (p * q) v) :
    p ∣ q.den ↔ v ≠ 0 := by
  obtain ⟨a, b, hb, hq, hv⟩ := h
  constructor
  · intro hd hzero
    rw [hzero, zero_mul] at hv
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hv.symm
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hbq : (b : ℚ) ≠ 0 := by
      have : b ≠ 0 := fun hz => hb (by simp [hz])
      exact_mod_cast this
    have he : q = Rat.divInt c b := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hbq]
      apply mul_left_cancel₀ hp
      simpa only [mul_assoc, Int.cast_mul, Int.cast_natCast] using hq
    have hc := Rat.den_dvd c b
    rw [← he] at hc
    exact hb ((ZMod.natCast_eq_zero_iff b p).mpr (hd.trans (Int.natCast_dvd_natCast.mp hc)))
  · intro hne
    have hi : a * (q.den : ℤ) = (p : ℤ) * q.num * (b : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← hq, ← Rat.mul_den_eq_num]
      ring
    have hm : (a : ZMod p) * q.den = 0 := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hi
    rw [← hv] at hm
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hm).resolve_left
      (mul_ne_zero hne hb))

/-- Weight of t^(k-1) after integration and multiplication by p. -/
private def weight (p k : ℕ) : ZMod p :=
  if p ∣ k then ((k / p : ℕ) : ZMod p)⁻¹ else 0

private lemma term (c : ℤ) {k : ℕ} (hk : 0 < k) (hkp : k < p * p) :
    Reduces (p * ((c : ℚ) / k)) ((c : ZMod p) * weight p k) := by
  have hp := (Fact.out : p.Prime).pos
  unfold weight
  split
  · rename_i h
    have h₀ : (k / p : ℕ) > 0 := Nat.div_pos (Nat.le_of_dvd hk h) hp
    have h₁ : k / p < p := (Nat.div_lt_iff_lt_mul hp).mpr hkp
    have hne : ((k / p : ℕ) : ZMod p) ≠ 0 :=
      fun he => h₁.not_ge (Nat.le_of_dvd h₀ ((ZMod.natCast_eq_zero_iff _ _).mp he))
    refine ⟨c, k / p, hne, ?_, by field_simp⟩
    have he : (p : ℚ) * ↑(k / p) = k := by exact_mod_cast Nat.mul_div_cancel' h
    field_simp
    linear_combination (c : ℚ) * he
  · rename_i h
    refine ⟨(p : ℤ) * c, k, mt (ZMod.natCast_eq_zero_iff _ _).mp h, ?_, by simp⟩
    push_cast
    field_simp

/-- The rising factorial with step u. Taking u = -1 gives the falling factorial. -/
def factorialPoly {R : Type*} [CommRing R] (u : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (X + C (u * i))

/-- Integral on [0,1] of the factorial polynomial. -/
def integral (u : ℤ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), ((factorialPoly u n).coeff i : ℚ) / (i + 1 : ℕ)

/-- A290317/A290318. Expand (x+t) falling n, then integrate in t from 0 to 1.
The binomial coefficient vanishes for i < j. -/
def row (n j : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), ((factorialPoly (-1 : ℤ) n).coeff i : ℚ) *
    i.choose j / (i - j + 1 : ℕ)

def rowLCM (n : ℕ) : ℕ := (range (n + 1)).lcm fun j => (row n j).den

/-- A002790. -/
def secondDen (n : ℕ) := (integral 1 n).den

theorem first_column (n : ℕ) : (integral (-1) n).den ∣ rowLCM n := by
  have h : integral (-1) n = row n 0 := by simp [row, integral]
  rw [h]
  exact dvd_lcm (mem_range.mpr (Nat.zero_lt_succ _))

private def residue (p n : ℕ) (f : (ZMod p)[X]) : ZMod p :=
  ∑ i ∈ range (n + 1), f.coeff i * weight p (i + 1)

private lemma mapped (u : ℤ) (n : ℕ) :
    (factorialPoly u n).map (Int.castRingHom (ZMod p)) =
    factorialPoly (u : ZMod p) n := by
  simp [factorialPoly, Polynomial.map_prod]

private lemma reduce (u : ℤ) {n : ℕ} (hn : n + 1 < p * p) :
    p ∣ (integral u n).den ↔ residue p n (factorialPoly (u : ZMod p) n) ≠ 0 := by
  apply Reduces.denom
  rw [integral, mul_sum, ← mapped, residue]
  refine Reduces.sum _ fun i hi => ?_
  rw [coeff_map, Int.coe_castRingHom]
  exact term _ (by omega) (by have := mem_range.mp hi; omega)

section Factorials

variable {R : Type*} [CommRing R] [Nontrivial R] (u : R)

private lemma degree_fac (n : ℕ) : (factorialPoly u n).natDegree = n := by
  unfold factorialPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

omit [Nontrivial R] in
private lemma monic_fac (n : ℕ) : (factorialPoly u n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

private lemma leading (n : ℕ) : (factorialPoly u n).coeff n = 1 := by
  simpa only [degree_fac] using (monic_fac u n).coeff_natDegree

omit [Nontrivial R] in
private lemma advance (n : ℕ) :
    factorialPoly u (n + 1) = factorialPoly u n * (X + C (u * n)) :=
  prod_range_succ _ _

private lemma next (m : ℕ) :
    2 * (factorialPoly u (m + 1)).coeff m = u * (m + 1) * m := by
  induction m with
  | zero => simp [factorialPoly]
  | succ m ih =>
    rw [advance u (m + 1), mul_add, coeff_add, coeff_mul_X, coeff_mul_C, leading]
    push_cast
    linear_combination ih

private lemma third (m : ℕ) :
    24 * (factorialPoly u (m + 2)).coeff m =
      u ^ 2 * (3 * (m + 2) - 1) * (m + 2) * (m + 1) * m := by
  induction m with
  | zero => simp [advance, mul_add]
  | succ m ih =>
    rw [advance u (m + 2), mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
    push_cast
    have h := next u (m + 1)
    push_cast at h
    linear_combination ih + 12 * u * (m + 1 + 1) * h

end Factorials

private lemma complete_block (u : ZMod p) (hu : u ≠ 0) :
    factorialPoly u p = X ^ p - X := by
  have he : factorialPoly u p = ∏ x : ZMod p, (X - C x) := by
    refine prod_bij (fun i _ => -(u * i)) (by simp) ?_ ?_ (by simp [sub_eq_add_neg])
    · intro i hi j hj h
      have hc : (i : ZMod p) = j := mul_left_cancel₀ hu (neg_injective h)
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val hc
    · intro x _
      refine ⟨(-x / u).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val]
      field_simp
  have hp := (Fact.out : p.Prime).one_lt
  have hm : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp
  apply (eq_of_monic_of_dvd_of_natDegree_le (monic_fac u p) hm _ _).symm
  · have h := prod_multiset_X_sub_C_dvd (X ^ p - X : (ZMod p)[X])
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    rw [hr] at h
    rw [he]
    exact h
  · rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp, degree_fac]

private lemma blocks (u : ZMod p) (hu : u ≠ 0) (a b : ℕ) :
    factorialPoly u (a * p + b) = (X ^ p - X) ^ a * factorialPoly u b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, show a * p + p + b = p + (a * p + b) by omega]
    unfold factorialPoly
    rw [prod_range_add]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    change factorialPoly u p * factorialPoly u (a * p + b) = _
    rw [complete_block u hu, ih, pow_succ', mul_assoc]
    rfl

private lemma residue_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → (ZMod p)[X]) :
    residue p n (∑ i ∈ s, f i) = ∑ i ∈ s, residue p n (f i) := by
  simp only [residue, finsetSum_coeff, sum_mul]
  rw [sum_comm]

private lemma residue_monomial {m n : ℕ} (c : ZMod p) (h : m ≤ n) :
    residue p n (C c * X ^ m) = c * weight p (m + 1) := by
  simp [residue, ite_mul, h]

/-- The t-th term of the block expansion is a signed, shifted copy
of the final incomplete block. -/
private def part (p a t : ℕ) (f : (ZMod p)[X]) :=
  C ((-1 : ZMod p) ^ (a - t) * a.choose t) * X ^ (p * t + (a - t)) * f

private lemma expansion (u : ZMod p) (hu : u ≠ 0) (a b : ℕ) :
    residue p (a * p + b) (factorialPoly u (a * p + b)) =
    ∑ t ∈ range (a + 1), residue p (a * p + b) (part p a t (factorialPoly u b)) := by
  rw [blocks u hu, sub_eq_add_neg, add_pow, sum_mul, residue_sum]
  refine sum_congr rfl fun t _ => ?_
  apply congrArg (residue p (a * p + b))
  unfold part
  rw [neg_pow, pow_add, pow_mul]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

private lemma extract {a b t : ℕ} (ht : t ≤ a) (u : ZMod p) :
    residue p (a * p + b) (part p a t (factorialPoly u b)) =
    ∑ i ∈ range (b + 1), ((-1 : ZMod p) ^ (a - t) * a.choose t *
      (factorialPoly u b).coeff i) * weight p (p * t + (a - t) + i + 1) := by
  have hp := (Fact.out : p.Prime).pos
  have he := as_sum_range_C_mul_X_pow' (factorialPoly u b)
    (n := b + 1) (by rw [degree_fac]; omega)
  unfold part
  conv_lhs => rw [he, mul_sum, residue_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add]
  apply residue_monomial
  have hi' := mem_range.mp hi
  have h : a - t ≤ (a - t) * p := Nat.le_mul_of_pos_right _ hp
  rw [Nat.sub_mul] at h
  have := Nat.mul_le_mul_right p ht
  rw [Nat.mul_comm p t]
  omega

/-- Write b = m + 2. The relation a + m + 1 = p forces the only
surviving index to be m + t. -/
private lemma weight_rule {a m t i : ℕ} (hp : 5 ≤ p) (ha : a + m + 1 = p)
    (ht : t ≤ a) (hi : i ≤ m + 2) :
    weight p (p * t + (a - t) + i + 1) =
    if i = m + t then ((t + 1 : ℕ) : ZMod p)⁻¹ else 0 := by
  unfold weight
  by_cases h : i = m + t
  · have he : p * t + (a - t) + i + 1 = p * (t + 1) := by rw [Nat.mul_succ]; omega
    rw [he, if_pos h, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ (by omega)]
  · rw [if_neg h, if_neg]
    rw [show p * t + (a - t) + i + 1 = p * t + (a - t + i + 1) by omega,
      Nat.dvd_add_right (dvd_mul_right ..)]
    intro hd
    have hle := Nat.le_of_dvd (show 0 < a - t + i + 1 by omega) hd
    have hd' : p ∣ (a - t + i + 1) - p := Nat.dvd_sub hd dvd_rfl
    have := Nat.le_of_dvd (show 0 < (a - t + i + 1) - p by omega) hd'
    omega

private lemma three_terms {a m : ℕ} (u : ZMod p) (hu : u ≠ 0) (hp : 5 ≤ p)
    (ha : a + m + 1 = p) (ha' : 2 ≤ a) :
    residue p (a * p + (m + 2)) (factorialPoly u (a * p + (m + 2))) =
    ∑ t ∈ range 3, ((-1 : ZMod p) ^ (a - t) * a.choose t *
      (factorialPoly u (m + 2)).coeff (m + t)) * ((t + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [expansion u hu]
  have sub : range 3 ⊆ range (a + 1) := range_mono (by omega)
  rw [← sum_subset sub]
  · refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    rw [extract (by omega), sum_eq_single_of_mem (m + t) (mem_range.mpr (by omega))]
    · rw [weight_rule hp ha (by omega) (by omega), if_pos rfl]
    · intro i hi h
      rw [weight_rule hp ha (by omega) (by have := mem_range.mp hi; omega), if_neg h, mul_zero]
  · intro t ht h
    have ht' := mem_range.mp ht
    have h' : 3 ≤ t := not_lt.mp (mt mem_range.mpr h)
    rw [extract (by omega)]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [weight_rule hp ha (by omega) (by omega), if_neg (by omega), mul_zero]

private def numerator {R : Type*} [CommRing R] (u a b : R) : R :=
  u ^ 2 * (3 * b - 1) * b * (b - 1) * (b - 2) -
    6 * a * u * b * (b - 1) + 4 * a * (a - 1)

private lemma small_ne (hp : 5 ≤ p) {k : ℕ} (hk : 0 < k) (h : k < 5) :
    (k : ZMod p) ≠ 0 :=
  fun h' => by
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp h')
    omega

private lemma two_unit (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using small_ne hp (k := 2) (by decide) (by decide)

private lemma three_unit (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  simpa using small_ne hp (k := 3) (by decide) (by decide)

private lemma scaled {a m : ℕ} (u : ZMod p) (hu : u ≠ 0) (hp : 5 ≤ p)
    (ha : a + m + 1 = p) (ha' : 2 ≤ a) :
    24 * residue p (a * p + (m + 2)) (factorialPoly u (a * p + (m + 2))) =
    (-1) ^ a * numerator u (a : ZMod p) (m + 2) := by
  have h₂ : (2 : ZMod p) ≠ 0 := two_unit hp
  have h₃ : (3 : ZMod p) ≠ 0 := three_unit hp
  have : NeZero (2 : ZMod p) := ⟨h₂⟩
  have h₁ : (-1 : ZMod p) ^ (a - 1) = -(-1) ^ a := by
    have h := pow_succ (-1 : ZMod p) (a - 1)
    rw [Nat.sub_add_cancel (by omega), mul_neg_one] at h
    rw [h, neg_neg]
  have h₀ : (-1 : ZMod p) ^ (a - 2) = (-1) ^ a := by
    have h := pow_add (-1 : ZMod p) (a - 2) 2
    rw [Nat.sub_add_cancel ha', neg_one_sq, mul_one] at h
    exact h.symm
  rw [three_terms u hu hp ha ha']
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add, mul_one,
    h₁, h₀, leading, Nat.cast_choose_two]
  have hx := next u (m + 1)
  push_cast at hx
  unfold numerator
  norm_num
  field_simp
  linear_combination 6 * third u m - 36 * (a : ZMod p) * hx

private lemma cancel {a : ZMod p} (ha : 3 * a = 2) :
    numerator (1 : ZMod p) a (1 - a) = 0 := by
  unfold numerator
  linear_combination a * (a - 1) ^ 2 * ha

private lemma survives {a : ZMod p} (hp : 5 ≤ p) (ha : 3 * a = 2) :
    numerator (-1 : ZMod p) a (1 - a) ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := two_unit hp
  have h₃ : (3 : ZMod p) ≠ 0 := three_unit hp
  have hz : a ≠ 0 := fun h => h₂ (by rw [← ha, h, mul_zero])
  have ho : a - 1 ≠ 0 := by
    intro h
    apply one_ne_zero (α := ZMod p)
    linear_combination ha - 3 * h
  have h : numerator (-1 : ZMod p) a (1 - a) = 2 * 2 * 3 * a * a * (a - 1) := by
    have h' := cancel ha
    unfold numerator at *
    linear_combination h'
  rw [h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h₂ h₂) h₃) hz) hz) ho

/-- With a = 2/3 modulo p in the standard representative range and
b = p + 1 - a, the prime divides the constant denominator but is
absent from the denominator of the second Cauchy number. -/
theorem separation (hp : 5 ≤ p) {a m : ℕ} (ha : a + m + 1 = p) (ha' : 2 ≤ a)
    (h : 3 * (a : ZMod p) = 2) :
    p ∣ rowLCM (a * p + (m + 2)) ∧ ¬ p ∣ secondDen (a * p + (m + 2)) := by
  have hn : a * p + (m + 2) + 1 < p * p := by
    nlinarith [Nat.mul_le_mul_left m hp, congrArg (· * p) ha]
  have hb : (m : ZMod p) + 2 = 1 - a := by
    have he := congrArg (Nat.cast : ℕ → ZMod p) ha
    push_cast at he
    rw [ZMod.natCast_self] at he
    linear_combination he
  constructor
  · refine dvd_trans ?_ (first_column _)
    rw [reduce _ hn, Int.cast_neg, Int.cast_one]
    intro he
    have hs := scaled (-1 : ZMod p) (by simp) hp ha ha'
    rw [he, mul_zero, hb] at hs
    exact mul_ne_zero (pow_ne_zero a (by simp : (-1 : ZMod p) ≠ 0))
      (survives hp h) hs.symm
  · rw [secondDen, reduce _ hn, Int.cast_one, not_not]
    have h₂ : (2 : ZMod p) ≠ 0 := two_unit hp
    have h₃ : (3 : ZMod p) ≠ 0 := three_unit hp
    have h₂₄ : (24 : ZMod p) ≠ 0 := by
      rw [show (24 : ZMod p) = 2 ^ 3 * 3 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h₂) h₃
    have hs := scaled (1 : ZMod p) one_ne_zero hp ha ha'
    rw [hb, cancel h, mul_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left h₂₄

/-- Each prime p ≥ 5 supplies a row n between p and p² with a missing prime. -/
theorem prime_witness (hp : 5 ≤ p) :
    ∃ n, p ≤ n ∧ n + 1 < p * p ∧ p ∣ rowLCM n ∧ ¬ p ∣ secondDen n := by
  have h₃ : (3 : ZMod p) ≠ 0 := three_unit hp
  let a := (2 / 3 : ZMod p).val
  have ha : a < p := ZMod.val_lt _
  have h : 3 * (a : ZMod p) = 2 := by
    unfold a
    rw [ZMod.natCast_zmod_val]
    field_simp
  have ha' : 2 ≤ a := by
    by_contra! hu
    rcases (show a = 0 ∨ a = 1 by omega) with ha₀ | ha₁
    · rw [ha₀, Nat.cast_zero, mul_zero] at h
      exact two_unit hp h.symm
    · rw [ha₁, Nat.cast_one, mul_one] at h
      exact one_ne_zero (α := ZMod p) (by linear_combination h)
  let m := p - a - 1
  have hm : a + m + 1 = p := by unfold m; omega
  refine ⟨a * p + (m + 2), ?_, ?_, separation hp hm ha' h⟩
  · exact (Nat.le_mul_of_pos_left _ (by omega : 0 < a)).trans (Nat.le_add_right ..)
  · nlinarith [Nat.mul_le_mul_left m hp, congrArg (· * p) hm]

/-- In particular infinitely many rows violate the proposed equality. -/
theorem unbounded (N : ℕ) : ∃ n ≥ N, rowLCM n ≠ secondDen n := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max N 5)
  have : Fact q.Prime := ⟨hprime⟩
  obtain ⟨n, hn, _, h₁, h₂⟩ := prime_witness (p := q) (by omega)
  exact ⟨n, by omega, fun he => h₂ (he ▸ h₁)⟩

end CauchyRows
