import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.IntervalCases

/-!
# Signed cubic steps (OEIS A250230)

Use the exponent-three case of Fermat's theorem to locate the repeated
entry. Compressing it leaves a return or a proper arithmetic progression.
-/

namespace CubicSteps

open Finset

/-- Choose the sign of each difference before cubing. Cubing is odd. -/
def Signed (x y z : ℤ) : Prop :=
  ∃ a b c : ℤ, (a = x ∨ a = -x) ∧ (b = y ∨ b = -y) ∧ (c = z ∨ c = -z) ∧
    a ^ 3 + b ^ 3 + c ^ 3 = 0

private lemma two_cubes {x y : ℤ} (h : x ^ 3 + y ^ 3 = 0) : x = -y := by
  apply (show Odd 3 by decide).pow_injective
  change x ^ 3 = (-y) ^ 3
  rw [show (-y) ^ 3 = -(y ^ 3) by ring]
  omega

theorem signed_iff (x y z : ℤ) : Signed x y z ↔
    (x = 0 ∧ (y = z ∨ y = -z)) ∨ (y = 0 ∧ (x = z ∨ x = -z)) ∨
    (z = 0 ∧ (x = y ∨ x = -y)) := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    by_cases h₁ : a = 0
    · have h₂ : b = -c := two_cubes (by simpa [h₁] using h)
      left
      omega
    by_cases h₂ : b = 0
    · have h₃ : a = -c := two_cubes (by simpa [h₂] using h)
      right; left
      omega
    have h₃ : c = 0 := by
      by_contra hn
      apply fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree a b (-c) h₁ h₂
        (neg_ne_zero.mpr hn)
      rw [show (-c) ^ 3 = -(c ^ 3) by ring]
      omega
    have h₄ : a = -b := two_cubes (by simpa [h₃] using h)
    right; right
    omega
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨0, y, -y, Or.inl rfl, Or.inl rfl, by omega, by ring⟩
    · exact ⟨x, 0, -x, Or.inl rfl, Or.inl rfl, by omega, by ring⟩
    · exact ⟨x, -x, 0, Or.inl rfl, by omega, Or.inl rfl, by ring⟩

/-- The original bounded four-tuples, with no choice of sign recorded. -/
noncomputable def words (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  let r := range (n + 1)
  exact (r ×ˢ r ×ˢ r ×ˢ r).filter fun (a, b, c, d) =>
    Signed ((b : ℤ) - a) ((c : ℤ) - b) ((d : ℤ) - c)

private lemma mem_words (n a b c d : ℕ) : (a, b, c, d) ∈ words n ↔
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧
    ((a = b ∧ (b = d ∨ b + d = 2 * c)) ∨ (b = c ∧ (a = d ∨ a + d = 2 * b)) ∨
      (c = d ∧ (a = c ∨ a + c = 2 * b))) := by
  simp only [words, mem_filter, mem_product, mem_range, signed_iff]
  omega

private def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let r := range (n + 1)
  (r ×ˢ r ×ˢ r).filter fun (x, y, z) => x ≠ y ∧ (x = z ∨ x + z = 2 * y)

private lemma mem_triples (n x y z : ℕ) : (x, y, z) ∈ triples n ↔
    x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ x ≠ y ∧ (x = z ∨ x + z = 2 * y) := by
  simp only [triples, mem_filter, mem_product, mem_range]
  omega

/-- Duplicate the first, second or third letter. Constants are encoded separately. -/
private def expand : ℕ ⊕ ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | .inl x => (x, x, x, x)
  | .inr (i, x, y, z) =>
    if i = 0 then (x, x, y, z) else if i = 1 then (x, y, y, z) else (x, y, z, z)

private lemma compression (n : ℕ) :
    (words n).card = n + 1 + 3 * (triples n).card := by
  have h : ((range (n + 1)).disjSum (range 3 ×ˢ triples n)).card = (words n).card := by
    apply card_bij (fun a _ => expand a)
    · rintro (x | ⟨i, x, y, z⟩) ha
      · simp only [inl_mem_disjSum, mem_range] at ha
        simp [expand, mem_words, Nat.lt_succ_iff.mp ha]
      · simp only [inr_mem_disjSum, mem_product, mem_range, mem_triples] at ha
        simp only [expand]
        split_ifs <;> rw [mem_words] <;> omega
    · rintro (x | ⟨i, x, y, z⟩) ha (u | ⟨j, u, v, w⟩) hb he <;>
        simp only [inl_mem_disjSum, inr_mem_disjSum, mem_range, mem_product, mem_triples] at ha hb <;>
        simp only [expand] at he <;> (try split_ifs at he) <;>
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at he ⊢ <;> omega
    · rintro ⟨a, b, c, d⟩ ha
      rw [mem_words] at ha
      by_cases hc : a = b ∧ b = c
      · refine ⟨.inl a, ?_, ?_⟩ <;> simp [expand] <;> omega
      rcases ha.2.2.2.2 with h₁ | h₂ | h₃
      · refine ⟨.inr (0, a, c, d), ?_, ?_⟩ <;> simp [expand, mem_triples] <;> omega
      · refine ⟨.inr (1, a, b, d), ?_, ?_⟩ <;> simp [expand, mem_triples] <;> omega
      · refine ⟨.inr (2, a, b, c), ?_, ?_⟩ <;> simp [expand, mem_triples] <;> omega
  simpa using h.symm

/-- The endpoints of a progression have the same parity. -/
private lemma progression (n e : ℕ) (he : e ≤ 1) :
    ((triples n).filter fun t => t.1 ≠ t.2.2 ∧ t.1 % 2 = e).card =
      (range ((n + 2 - e) / 2)).offDiag.card := by
  symm
  apply card_bij (fun (x, z) _ => (2 * x + e, x + z + e, 2 * z + e))
  · rintro ⟨x, z⟩ hx
    simp only [mem_offDiag, mem_range] at hx
    simp only [mem_filter, mem_triples]
    omega
  · rintro ⟨x, z⟩ _ ⟨a, b⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_triples] at h
    refine ⟨(x / 2, z / 2), ?_, ?_⟩ <;>
      simp only [mem_offDiag, mem_range, Prod.mk.injEq] <;> omega

private lemma returns (n : ℕ) :
    ((triples n).filter fun t => t.1 = t.2.2).card = (range (n + 1)).offDiag.card := by
  symm
  apply card_bij (fun (x, y) _ => (x, y, x))
  · rintro ⟨x, y⟩ h
    simp only [mem_offDiag, mem_range] at h
    rw [mem_filter, mem_triples]
    exact ⟨⟨by omega, by omega, by omega, h.2.2, Or.inl rfl⟩, rfl⟩
  · rintro ⟨x, y⟩ _ ⟨a, b⟩ _ h
    simp_all
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_triples] at h
    refine ⟨(x, y), ?_, ?_⟩ <;> simp [mem_offDiag] <;> omega

private lemma triple_count (n : ℕ) : (triples n).card =
    (range (n + 1)).offDiag.card + ((range ((n + 2) / 2)).offDiag.card +
      (range ((n + 1) / 2)).offDiag.card) := by
  rw [← card_filter_add_card_filter_not (s := triples n) (fun t => t.1 = t.2.2),
    returns, ← card_filter_add_card_filter_not (s := {t ∈ triples n | ¬t.1 = t.2.2})
      (fun t => t.1 % 2 = 0), filter_filter, filter_filter]
  have he (t : ℕ × ℕ × ℕ) : (¬t.1 % 2 = 0) ↔ t.1 % 2 = 1 := by omega
  simp only [he, progression n 0 (by decide), progression n 1 (by decide), Nat.sub_zero,
    show n + 2 - 1 = n + 1 by omega]

private lemma pairs (m : ℕ) :
    ((range m).offDiag.card : ℤ) = (m : ℤ) ^ 2 - m := by
  rw [offDiag_card, card_range, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]

/-- Hardin's two empirical laws in one identity, extended to the singleton alphabet. -/
theorem count (n : ℕ) :
    2 * ((words n).card : ℤ) = 9 * (n : ℤ) ^ 2 + 8 * n + 2 - 3 * ↑(n % 2) := by
  rw [compression, triple_count]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  rw [pairs, pairs, pairs]
  have he : (((n + 2) / 2 : ℕ) : ℤ) = (n / 2 : ℕ) + (1 : ℤ) := by omega
  rw [he]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : (n : ℤ) = 2 * (n / 2 : ℕ) := by omega
    rw [h, show (n + 1) / 2 = n / 2 by omega]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    rw [hn]
    ring
  · have hn : (n : ℤ) = 2 * (n / 2 : ℕ) + 1 := by omega
    rw [h, show (n + 1) / 2 = n / 2 + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hn]
    ring

/-- The offset is one. Do not introduce the count for the singleton alphabet at zero. -/
noncomputable def a (n : ℕ) : ℤ := if n = 0 then 0 else (words n).card

theorem recurrence (n : ℕ) (hn : 0 < n) :
    a (n + 4) = 2 * a (n + 3) - 2 * a (n + 1) + a n := by
  simp (disch := omega) only [a, if_neg]
  have h₄ := count (n + 4)
  have h₃ := count (n + 3)
  have h₁ := count (n + 1)
  rw [show (n + 4) % 2 = n % 2 by omega] at h₄
  rw [show (n + 3) % 2 = (n + 1) % 2 by omega] at h₃
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h₄ h₃ h₁
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination h₄ - 2 * h₃ + 2 * h₁ - count n

open PowerSeries

private def gap (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - if k ≤ n then f (n - k) else 0

private lemma gap_series (k : ℕ) (f : ℕ → ℤ) :
    PowerSeries.mk f * (1 - X ^ k) = PowerSeries.mk (gap k f) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk]
  simp [gap]

private def initial (n : ℕ) : ℤ :=
  (if n = 1 then 8 else 0) + (if n = 2 then 11 else 0) -
  (if n = 3 then 2 else 0) + (if n = 4 then 1 else 0)

private lemma cleared : gap 1 (gap 1 (gap 2 a)) = initial := by
  funext n
  by_cases h : n < 5
  · have h₁ := count 1
    have h₂ := count 2
    have h₃ := count 3
    have h₄ := count 4
    norm_num at h₁ h₂ h₃ h₄
    interval_cases n <;> norm_num [initial, gap, a] <;> omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    have hi : initial (4 + m) = 0 := by
      simp (disch := omega) only [initial, if_neg, add_zero, sub_zero]
    rw [hi, Nat.add_comm]
    have hr := recurrence m (by omega)
    simp (disch := omega) only [gap, if_pos, show m + 4 - 1 = m + 3 by omega,
      show m + 3 - 1 = m + 2 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel]
    omega

/-- Barker's generating function, in the ring of formal power series. -/
theorem series :
    PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) =
      C 8 * X ^ 1 + C 11 * X ^ 2 - C 2 * X ^ 3 + C 1 * X ^ 4 := by
  have h (f : ℕ → ℤ) : PowerSeries.mk f * (1 - X) = PowerSeries.mk (gap 1 f) := by
    simpa using gap_series 1 f
  rw [show (1 - (X : PowerSeries ℤ)) ^ 3 * (1 + X) = (1 - X ^ 2) * (1 - X) * (1 - X)
    by ring, ← mul_assoc, ← mul_assoc, gap_series, h, h, cleared]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_mk, initial]

end CubicSteps
