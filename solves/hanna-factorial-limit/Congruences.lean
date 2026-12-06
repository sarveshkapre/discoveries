import Source
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

namespace HannaFactorial

open Finset PowerSeries
noncomputable section

private abbrev F := ZMod 3
private abbrev PS := PowerSeries F
private abbrev x : PS := PowerSeries.X

def IsThreePower (n : ℕ) : Prop := ∃ e : ℕ, n = 3 ^ e

private theorem power_three_mul (n : ℕ) : IsThreePower (3 * n) ↔ IsThreePower n := by
  constructor
  · rintro ⟨(_ | e), he⟩
    · simp at he
    · exact ⟨e, by rw [pow_succ'] at he; omega⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e + 1, by rw [pow_succ']⟩

private theorem power_dvd {n : ℕ} (h : IsThreePower n) (hn : n ≠ 1) : 3 ∣ n := by
  obtain ⟨(_ | e), rfl⟩ := h
  · exact (hn rfl).elim
  · exact ⟨3 ^ e, by rw [pow_succ']⟩

noncomputable instance powerDecidable (n : ℕ) : Decidable (IsThreePower n) := Classical.propDecidable _

private def P : PS := PowerSeries.mk fun n => if IsThreePower n then 1 else 0

private theorem cube_expand (f : PS) : f ^ 3 = expand 3 (by decide) f := by
  have h := (MvPowerSeries.map_frobenius_expand 3 (by decide) (f := f)).symm
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h

private theorem P_eq : P = x + P ^ 3 := by
  rw [cube_expand]
  ext n
  by_cases hd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hn : 3 * m ≠ 1 := by omega
    simp [P, coeff_X, hn, power_three_mul]
  · have he : IsThreePower n ↔ n = 1 := ⟨fun h => by
      by_contra hn
      exact hd (power_dvd h hn), fun h => ⟨0, h⟩⟩
    rw [map_add, coeff_expand_of_not_dvd 3 (by decide) P hd, add_zero]
    simp [P, coeff_X, he]

private def D : PS := PowerSeries.mk fun n => coeff (n + 1) P

private theorem xD : x * D = P := by
  ext (_ | n)
  · simp [P, IsThreePower, (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)).symm]
  · rw [mul_comm, coeff_succ_mul_X]
    simp [D]

private theorem D_eq : D = 1 + x ^ 2 * D ^ 3 := by
  apply mul_left_cancel₀ (show x ≠ 0 from X_ne_zero)
  calc
    x * D = P := xD
    _ = x + P ^ 3 := P_eq
    _ = x * (1 + x ^ 2 * D ^ 3) := by rw [← xD]; ring

private def Q : PS := D ^ 2 + x * D ^ 3

private theorem Q_identity : x ^ 2 * Q = P + P ^ 2 - x := by
  have h : P - x = P ^ 3 := by linear_combination P_eq
  rw [show P + P ^ 2 - x = (P - x) + P ^ 2 by ring, h, ← xD, Q]
  ring

private theorem three_zero : (3 : PS) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := F)) 3, show (3 : F) = 0 by decide, map_zero]

private theorem Q_deriv : x * derivative F Q = P * Q := by
  have hd := congrArg (derivative F) D_eq
  simp only [map_add, derivative_one, zero_add, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X] at hd
  have h3 := three_zero
  have h4 : (4 : PS) = 1 := by linear_combination h3
  have hd' : derivative F D = 2 * x * D ^ 3 := by
    simp only [Nat.cast_ofNat, h3, zero_mul, mul_zero, zero_add] at hd
    linear_combination hd
  rw [← xD, Q]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X, Nat.cast_ofNat, h3, zero_mul, mul_zero,
    zero_add, hd']
  linear_combination (x ^ 2 * D ^ 4) * (h4 : (4 : PS) = 1)

private theorem Q_expand : Q = 1 + (x - x ^ 2) * D ^ 3 + x ^ 4 * (D ^ 2) ^ 3 := by
  have h3 := three_zero
  have h₂ : D ^ 2 = (1 + x ^ 2 * D ^ 3) ^ 2 := congrArg (fun f : PS => f ^ 2) D_eq
  calc
    Q = (1 + x ^ 2 * D ^ 3) ^ 2 + x * D ^ 3 := by
      unfold Q
      exact congrArg (fun z => z + x * D ^ 3) h₂
    _ = _ := by linear_combination (x ^ 2 * D ^ 3) * h3

private theorem Q_dvd_zero {n : ℕ} (hn : 0 < n) (hd : 3 ∣ n) : coeff n Q = 0 := by
  rw [Q_expand, cube_expand, cube_expand, sub_mul]
  simp only [map_add, map_sub, coeff_one, if_neg hn.ne']
  rw [show x * expand 3 (by decide) D = x ^ 1 * expand 3 (by decide) D by simp,
    coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  have h₁ : ¬ 3 ∣ n - 1 := by omega
  have h₂ : ¬ 3 ∣ n - 2 := by omega
  have h₄ : 4 ≤ n → ¬ 3 ∣ n - 4 := by omega
  simp [coeff_expand_of_not_dvd 3 (by decide) D h₁,
    coeff_expand_of_not_dvd 3 (by decide) D h₂]
  intro h
  let e := expand (R := F) 3 (by decide)
  change coeff (n - 4) ((e D) ^ 2) = 0
  have hp : e (D ^ 2) = (e D) ^ 2 := e.map_pow D 2
  rw [← hp]
  exact coeff_expand_of_not_dvd 3 (by decide) (D ^ 2) (h₄ h)

private theorem P_zero : coeff 0 P = 0 := by
  simp [P, IsThreePower, (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)).symm]

private theorem P_one : coeff 1 P = 1 := by
  simp [P, IsThreePower, show ∃ k : ℕ, 1 = 3 ^ k from ⟨0, rfl⟩]

private theorem Q_zero : coeff 0 Q = 1 := by
  simp [Q, D, P_one, coeff_zero_eq_constantCoeff]

private theorem Q_one : coeff 1 Q = 1 := by
  have h := congrArg (coeff 3) Q_identity
  change coeff (1 + 2) (X ^ 2 * Q) = _ at h
  rw [coeff_X_pow_mul] at h
  have hp : coeff 3 P = 1 := by simp [P, IsThreePower, show ∃ k : ℕ, 3 = 3 ^ k from ⟨1, rfl⟩]
  have hp₂ : coeff 2 P = 0 := by simp [P, show ¬ IsThreePower 2 from fun h => by
    have := power_dvd h (by decide); omega]
  rw [map_sub, map_add, hp, pow_two, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [Finset.sum_range_succ, P_zero, P_one, hp₂, coeff_X] using h

private def conv (a b : ℕ → F) (n : ℕ) : F :=
  ∑ k ∈ Icc 1 (n - 1), b k * a (n - k)

private theorem candidate_conv {n : ℕ} (hn : 2 ≤ n) :
    (n : F) * coeff n Q = coeff n P + conv (fun i => coeff i P) (fun i => coeff i Q) n := by
  have h := congrArg (coeff n) Q_deriv
  have hcut : range (n + 1) = insert n (insert 0 (Icc 1 (n - 1))) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [mul_comm x, show n = (n - 1) + 1 by omega, coeff_succ_mul_X, coeff_derivative] at h
  rw [show n - 1 + 1 = n by omega, show (↑(n - 1) : F) + 1 = n by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : F))
      (show n - 1 + 1 = n by omega)] at h
  rw [mul_comm P, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, hcut,
    sum_insert (by simp; omega), sum_insert (by simp), Nat.sub_self, Nat.sub_zero,
    P_zero, Q_zero, mul_zero, one_mul, zero_add] at h
  simpa [conv, mul_comm] using h

private theorem aFactor_cast {n : ℕ} (hn : 2 ≤ n) :
    (aFactor n : F) = (n : F)^2 - 1 := by
  unfold aFactor
  have hp : 0 < n ^ 2 := by positivity
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h4 : (4 : F) = 1 := by decide
  rw [h4, one_mul]

private theorem candidate_step {n : ℕ} (hn : 2 ≤ n) :
    let s := conv (fun i => coeff i P) (fun i => coeff i Q) n
    (coeff n P, coeff n Q) = ((aFactor n : F) * s, (4 : F) * n * s) := by
  simp only [Prod.mk.injEq]
  have hs := candidate_conv hn
  have h4 : (4 : F) = 1 := by decide
  rw [aFactor_cast hn, h4, one_mul]
  by_cases hd : 3 ∣ n
  · have hq := Q_dvd_zero (by omega) hd
    have hz : (n : F) = 0 := by
      obtain ⟨q, rfl⟩ := hd
      push_cast
      simp [show (3 : F) = 0 by decide]
    rw [hz, hq] at hs ⊢
    constructor
    · linear_combination -hs
    · ring
  · have hp : coeff n P = 0 := by
      simp [P, show ¬ IsThreePower n from fun h => hd (power_dvd h (by omega))]
    have hsq : (n : F)^2 = 1 := by
      have hpow := Nat.mod_add_div n 3
      have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hn' : (n : F) = (↑(n % 3) : F) := by
        nth_rw 1 [← hpow]
        push_cast
        simp [show (3 : F) = 0 by decide]
      rw [hn']
      rcases hmod with h | h <;> rw [h] <;> decide
    rw [hp, zero_add] at hs
    rw [hp, hsq, sub_self, zero_mul]
    constructor
    · rfl
    · linear_combination (n : F) * hs - coeff n Q * hsq

private theorem term_matches (n : ℕ) :
    ((term n).1 : F) = coeff n P ∧ ((term n).2 : F) = coeff n Q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp [show term 0 = (0, 1) from rfl, P_zero, Q_zero]
      · simp [term_one, P_one, Q_one]
    · have hn : 2 ≤ n := by omega
      have hc : (↑(∑ k ∈ Icc 1 (n - 1), (term k).2 * (term (n - k)).1) : F) =
          conv (fun i => coeff i P) (fun i => coeff i Q) n := by
        push_cast
        apply sum_congr rfl
        intro k hk
        obtain ⟨hl, hu⟩ := mem_Icc.mp hk
        rw [(ih k (by omega)).2, (ih (n - k) (by omega)).1]
      have hst := candidate_step hn
      rw [term_step hn]
      dsimp only
      simp only [Nat.cast_mul, Nat.cast_ofNat, hc]
      exact ⟨(congrArg Prod.fst hst).symm, (congrArg Prod.snd hst).symm⟩

/-- Hanna's first congruence, for the same coefficients as the limit theorem. -/
theorem hanna_mod_three (n : ℕ) :
    ((term n).1 : ZMod 3) = (if IsThreePower n then 1 else 0) := by
  rw [(term_matches n).1]
  simp [P]

/-- The companion generating function's coefficients are given by the square
and linear terms of the lacunary series, with a shift by two. -/
theorem companion_mod_three_coeff (n : ℕ) :
    ((term n).2 : ZMod 3) = coeff (n + 2) (P + P ^ 2) := by
  rw [(term_matches n).2]
  have h := congrArg (coeff (n + 2)) Q_identity
  change coeff (n + 2) (X ^ 2 * Q) = _ at h
  rw [coeff_X_pow_mul, map_sub, coeff_X] at h
  simp [show n + 2 ≠ 1 by omega] at h
  exact h

private theorem three_pow_mod_succ (k : ℕ) : (3 ^ (k + 1)) % 3 = 0 := by
  rw [pow_succ]
  simp

private theorem zero_left {b c d : ℕ} (h : 1 + 3 ^ b = 3 ^ c + 3 ^ d)
    (hcd : c ≤ d) : c = 0 := by
  by_contra hh
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hm := congrArg (fun t : ℕ => t % 3) h
  cases b <;> simp [Nat.add_mod, three_pow_mod_succ] at hm

private theorem ordered_powers_unique {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : 3 ^ a + 3 ^ b = 3 ^ c + 3 ^ d) : a = c ∧ b = d := by
  induction a generalizing b c d with
  | zero =>
    rw [pow_zero] at h
    have hc := zero_left h hcd
    subst c
    exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) (by simpa using h)⟩
  | succ a ih =>
    cases c with
    | zero =>
      have hz := zero_left (by simpa using h.symm) hab
      omega
    | succ c =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [pow_succ] at h
      obtain ⟨h₁, h₂⟩ := ih (by omega : a ≤ b') (by omega : c ≤ d') (by omega)
      exact ⟨by omega, by omega⟩

private theorem no_sum_power {a b c : ℕ} : 3^a + 3^b ≠ 3^c := by
  induction c generalizing a b with
  | zero =>
    have ha : 0 < (3 : ℕ)^a := by positivity
    have hb : 0 < (3 : ℕ)^b := by positivity
    simp only [pow_zero]
    omega
  | succ c ih =>
    intro h
    have hm := congrArg (fun t : ℕ => t % 3) h
    cases a with
    | zero => cases b <;> simp [Nat.add_mod, three_pow_mod_succ] at hm
    | succ a =>
      cases b with
      | zero => simp [Nat.add_mod, three_pow_mod_succ] at hm
      | succ b =>
        simp only [pow_succ] at h
        exact ih (by omega : 3^a + 3^b = 3^c)

private theorem product_support {a b k m : ℕ} (hk : k ≤ m)
    (hm : m = 3^a + 3^b) (hab : a ≤ b) (h1 : IsThreePower k) (h2 : IsThreePower (m - k)) :
    k = 3^a ∨ k = 3^b := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hh : 3^i + 3^j = 3^a + 3^b := by omega
  by_cases hij : i ≤ j
  · obtain ⟨rfl, _⟩ := ordered_powers_unique hij hab hh
    exact Or.inl hi
  · obtain ⟨_, rfl⟩ := ordered_powers_unique (by omega : j ≤ i) hab (by simpa [Nat.add_comm] using hh)
    exact Or.inr hi

private theorem square_coeff (a b : ℕ) (hab : a ≤ b) :
    coeff (3^a + 3^b) (P ^ 2) = if a = b then 1 else 2 := by
  classical
  let m := (3 : ℕ)^a + 3^b
  change coeff m (P ^ 2) = _
  rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (k : ℕ) := coeff k P * coeff (m - k) P
  change ∑ k ∈ range (m + 1), f k = _
  have hsub : ({3^a, 3^b} : Finset ℕ) ⊆ range (m + 1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [m, mem_range]
  have hv (k : ℕ) (hk : k ∈ range (m + 1)) (hout : k ∉ ({3^a, 3^b} : Finset ℕ)) :
      f k = 0 := by
    by_cases h1 : IsThreePower k
    · by_cases h2 : IsThreePower (m - k)
      · exact (hout (by simpa using product_support (by simpa using hk) rfl hab h1 h2)).elim
      · simp [f, P, h2]
    · simp [f, P, h1]
  rw [← sum_subset hsub hv]
  have ha : f (3^a) = 1 := by
    simp [f, m, show (3 : ℕ)^a + 3^b - 3^a = 3^b by simp, P, IsThreePower]
  have hb : f (3^b) = 1 := by
    simp [f, m, show (3 : ℕ)^a + 3^b - 3^b = 3^a by simp, P, IsThreePower]
  by_cases h : a = b
  · subst b
    simp [ha]
  · have hne : (3:ℕ)^a ≠ 3^b := fun he => h (Nat.pow_right_injective (by decide) he)
    rw [sum_insert (by simpa using hne)]
    simp [ha, hb, h]
    decide

private theorem square_coeff_zero {m : ℕ} (h : ¬ ∃ a b : ℕ, m = 3^a + 3^b) :
    coeff m (P ^ 2) = 0 := by
  rw [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_eq_zero
  intro k hk
  by_cases h1 : IsThreePower k
  · by_cases h2 : IsThreePower (m - k)
    · obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have hk' := mem_range.mp hk
      exact (h ⟨a, b, by omega⟩).elim
    · simp [P, h2]
  · simp [P, h1]

/-- Hanna's mod-three conjecture for A397245, with no bound on the index. -/
theorem companion_mod_three (n : ℕ) :
    ((term n).2 : ZMod 3) = 2 ↔ ∃ a b : ℕ, a < b ∧ n + 2 = 3^a + 3^b := by
  classical
  rw [companion_mod_three_coeff, map_add]
  by_cases hsum : ∃ a b : ℕ, n + 2 = 3^a + 3^b
  · obtain ⟨a, b, hm⟩ : ∃ a b : ℕ, a ≤ b ∧ n + 2 = 3^a + 3^b := by
      obtain ⟨a, b, h⟩ := hsum
      by_cases hh : a ≤ b
      · exact ⟨a, b, hh, h⟩
      · exact ⟨b, a, by omega, by simpa [Nat.add_comm] using h⟩
    obtain ⟨hab, he⟩ := hm
    rw [he, square_coeff a b hab]
    have hno : ¬ IsThreePower (3^a + 3^b) := by
      rintro ⟨c, hc⟩
      exact no_sum_power hc
    simp only [P, coeff_mk, hno, if_false, zero_add]
    by_cases hh : a = b
    · rw [if_pos hh]
      have h12 : (1 : F) ≠ 2 := by decide
      simp only [h12, false_iff]
      rintro ⟨i, j, hij, hs⟩
      have := ordered_powers_unique hab (Nat.le_of_lt hij) hs
      omega
    · rw [if_neg hh]
      exact iff_of_true rfl ⟨a, b, by omega, rfl⟩
  · rw [square_coeff_zero hsum, add_zero]
    simp only [P, coeff_mk]
    have h12 : (1 : F) ≠ 2 := by decide
    have h02 : (0 : F) ≠ 2 := by decide
    constructor
    · intro hz
      split_ifs at hz <;> contradiction
    · rintro ⟨a, b, _, h⟩
      exact (hsum ⟨a, b, h⟩).elim

#print axioms hanna_mod_three
#print axioms companion_mod_three

end
end HannaFactorial
