module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace CompositePartitions

open Matrix

/-- The digit-2 matrix in base 6 over the field with two elements, at denominator degree 5. -/
def digitTwoModTwo : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 1, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     0, 1, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 0]

/-- The digit-2 matrix in base 6 over the field with three elements, at denominator degree 2. -/
def digitTwoModThree : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![0, 2, 1;
     0, 0, 0;
     0, 0, 0]

/-- The digit-2 matrix in base 6 modulo eight, at denominator degree 6. -/
def digitTwoModEight : Matrix (Fin 7) (Fin 7) (ZMod 8) :=
  !![6, 4, 1, 0, 0, 0, 0;
     4, 4, 1, 0, 5, 4, 6;
     4, 4, 3, 0, 1, 4, 4;
     7, 0, 5, 4, 4, 4, 4;
     3, 0, 7, 4, 4, 4, 7;
     0, 0, 7, 4, 2, 4, 3;
     0, 0, 0, 0, 0, 0, 0]

def initialModEight : Fin 7 → ZMod 8 := ![1, 2, 7, 4, 7, 2, 1]

theorem digitTwoModTwo_pow : digitTwoModTwo ^ 6 = digitTwoModTwo ^ 2 := by decide +kernel
theorem digitTwoModThree_pow : digitTwoModThree ^ 2 = 0 := by decide +kernel
theorem digitTwoModEight_pow : digitTwoModEight ^ 18 = digitTwoModEight ^ 2 := by decide +kernel

theorem digitTwoModEight_seed :
    ((digitTwoModEight ^ 16) *ᵥ initialModEight) 0 = 4 ∧
      ((digitTwoModEight ^ 24) *ᵥ initialModEight) 0 = 0 := by decide +kernel

/-- Lift a seed divisible by four when each available shift toggles just the next bit. -/
theorem lift_every_bit (f : ℕ → ℕ) (t₀ : ℕ) (h₀ : 4 ∣ f t₀) :
    ∀ a : ℕ, (∀ j < a, ∀ t : ℕ, t₀ ≤ t → t % 8 = t₀ % 8 →
      f (t + 8 * 2 ^ j) ≡ f t + 2 ^ (j + 2) [MOD 2 ^ (j + 3)]) →
      ∃ t ≥ t₀, t % 8 = t₀ % 8 ∧ 2 ^ (a + 2) ∣ f t := by
  intro a
  induction a with
  | zero => exact fun _ => ⟨t₀, le_rfl, rfl, h₀⟩
  | succ a ih =>
    intro flip
    obtain ⟨t, ht, hres, hdvd⟩ := ih (fun j hj => flip j (Nat.lt_succ_of_lt hj))
    have hpow : (2 : ℕ) ^ (a + 3) = 2 ^ (a + 2) * 2 := pow_succ _ _
    by_cases hzero : 2 ^ (a + 3) ∣ f t
    · exact ⟨t, ht, hres, hzero⟩
    obtain ⟨u, hu⟩ := hdvd
    have huodd : u % 2 = 1 := by
      by_contra! hf
      have huv : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨v, hv⟩ := huv
      apply hzero
      use v
      rw [hu, hv, hpow, mul_assoc]
    have hsum : 2 ^ (a + 3) ∣ f t + 2 ^ (a + 2) := by
      obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero (show (u + 1) % 2 = 0 by omega)
      use v
      calc
        _ = 2 ^ (a + 2) * (u + 1) := by rw [hu, mul_add, mul_one]
        _ = _ := by rw [hv, hpow, mul_assoc]
    refine ⟨t + 8 * 2 ^ a, ht.trans (Nat.le_add_right _ _), ?_, ?_⟩
    · simpa only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hres
    · exact Nat.modEq_zero_iff_dvd.mp
        ((flip a (Nat.lt_succ_self a) t ht hres).trans (Nat.modEq_zero_iff_dvd.mpr hsum))

/-- A fixed three-adic tail condition persists while lifting the two-adic bits. -/
theorem lift_six_power (f : ℕ → ℕ) (a t₀ : ℕ) (h₀ : 4 ∣ f t₀)
    (three : ∀ t ≥ t₀, 3 ^ (a + 2) ∣ f t)
    (flip : ∀ j < a, ∀ t : ℕ, t₀ ≤ t → t % 8 = t₀ % 8 →
      f (t + 8 * 2 ^ j) ≡ f t + 2 ^ (j + 2) [MOD 2 ^ (j + 3)]) :
    ∃ t ≥ t₀, 6 ^ (a + 2) ∣ f t := by
  obtain ⟨t, ht, _, htwo⟩ := lift_every_bit f t₀ h₀ a flip
  have coprime : Nat.Coprime (2 ^ (a + 2)) (3 ^ (a + 2)) :=
    (show Nat.Coprime 2 3 by decide).pow _ _
  refine ⟨t, ht, ?_⟩
  simpa only [← mul_pow, show (2 : ℕ) * 3 = 6 by decide] using
    coprime.mul_dvd_of_dvd_of_dvd htwo (three t ht)

/-- The operator congruence at successive doubled shifts. Multiplying by a
long enough power of `T` guarantees the required divisibility. -/
theorem power_congruence {R : Type*} [Ring R] (T : R) (L : ℕ)
    (divisible : ∃ C : R, (T ^ 8 - 1) * T ^ L = (4 : ℕ) • C) :
    ∀ s : ℕ, ∃ C E : R,
      ((T ^ 8) ^ (2 ^ s) - 1) * T ^ (L * 2 ^ s) = (2 ^ (s + 2) : ℕ) • C ∧
      (((T ^ 8) ^ (2 ^ s) - 1) - (2 ^ s : ℕ) • (T ^ 8 - 1)) * T ^ (L * 2 ^ s) =
        (2 ^ (s + 3) : ℕ) • E := by
  intro s
  induction s with
  | zero =>
      obtain ⟨C, hC⟩ := divisible
      exact ⟨C, 0, by simpa using hC, by simp⟩
  | succ s ih =>
      obtain ⟨C, E, hC, hE⟩ := ih
      let W := (T ^ 8) ^ (2 ^ s) - 1
      let V := T ^ 8 - 1
      let K := L * 2 ^ s
      let X := T ^ K
      change W * X = (2 ^ (s + 2) : ℕ) • C at hC
      change (W - (2 ^ s : ℕ) • V) * X = (2 ^ (s + 3) : ℕ) • E at hE
      have hW : (T ^ 8) ^ (2 ^ (s + 1)) - 1 = (2 : ℕ) • W + W ^ 2 := by
        rw [pow_succ (2 : ℕ) s, pow_mul]
        unfold W
        noncomm_ring
      have hX : T ^ (L * 2 ^ (s + 1)) = X * X := by
        rw [pow_succ (2 : ℕ) s, ← Nat.mul_assoc, pow_mul, pow_two]
      have hc : Commute W X := by
        have ht : Commute T W :=
          (((Commute.refl T).pow_right 8).pow_right (2 ^ s)).sub_right (Commute.one_right T)
        exact ht.symm.pow_right K
      have hSquare : (W * X) ^ 2 = (2 ^ (2 * (s + 2)) : ℕ) • (C * C) := by
        rw [hC, pow_two, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]
        rw [show s + 2 + (s + 2) = 2 * (s + 2) by omega]
      have hFirst : (2 ^ (2 * (s + 2)) : ℕ) = 2 ^ (s + 3) * 2 ^ (s + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hSecond : (2 ^ (2 * (s + 2)) : ℕ) = 2 ^ (s + 4) * 2 ^ s := by
        rw [← pow_add]
        congr 1
        omega
      refine ⟨C * X + (2 ^ (s + 1) : ℕ) • (C * C),
        E * X + (2 ^ s : ℕ) • (C * C), ?_, ?_⟩
      · rw [hW, hX, add_mul, smul_mul_assoc, ← mul_assoc W X, ← pow_two X,
          ← hc.mul_pow, hSquare, hFirst, hC, smul_mul_assoc,
          ← mul_smul (2 : ℕ) (2 ^ (s + 2)), ← pow_succ' (2 : ℕ) (s + 2),
          show s + 1 + 2 = s + 3 by omega, smul_add, mul_smul]
      · have hrearrange : ((2 : ℕ) • W + W ^ 2 - (2 ^ (s + 1) : ℕ) • V) * (X * X) =
            (2 : ℕ) • (((W - (2 ^ s : ℕ) • V) * X) * X) + (W * X) ^ 2 := by
          rw [hc.mul_pow, pow_succ' (2 : ℕ) s, mul_smul]
          simp only [two_nsmul, pow_two]
          noncomm_ring
        rw [hW, hX, hrearrange, hE, hSquare, hSecond, smul_mul_assoc,
          ← mul_smul (2 : ℕ) (2 ^ (s + 3)), ← pow_succ' (2 : ℕ) (s + 3),
          show s + 1 + 3 = s + 4 by omega, smul_add, mul_smul]

/-- A sequence whose high values occupy one eventual residue class per two-adic
level cannot be eventually periodic modulo two. -/
theorem parity_not_eventually_periodic (g β : ℕ → ℕ)
    (levels : ∀ j : ℕ, ∃ M : ℕ, ∀ u ≥ M,
      j + 2 ≤ g u ↔ u ≡ β j [MOD 2 ^ j]) :
    ¬ ∃ P > 0, ∃ M : ℕ, ∀ u ≥ M, g (u + P) % 2 = g u % 2 := by
  rintro ⟨P, hP, M, period⟩
  obtain ⟨h, oddPart, hodd, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd hP.ne'
  have hPsmall : 2 ^ h ∣ P := ⟨oddPart, hfactor⟩
  have hPlarge : ¬ 2 ^ (h + 1) ∣ P := by
    rintro ⟨v, hv⟩
    have heq : (2 : ℕ) ^ h * oddPart = 2 ^ h * (2 * v) := by
      rw [← hfactor, hv, pow_succ, mul_assoc]
    have htwo : oddPart = 2 * v := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) _) heq
    obtain ⟨q, hq⟩ := hodd
    omega
  obtain ⟨M₀, level₀⟩ := levels h
  obtain ⟨M₁, level₁⟩ := levels (h + 1)
  obtain ⟨M₂, level₂⟩ := levels (h + 2)
  let B := M + M₀ + M₁ + M₂
  let d := (2 : ℕ) ^ (h + 1)
  let u₀ := β (h + 1) + d * (B + 1)
  have hdpos : 0 < d := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hu₀ : B ≤ u₀ := by
    have hd : 1 ≤ d := hdpos
    have hmul := Nat.mul_le_mul_right (B + 1) hd
    dsimp only [u₀]
    omega
  have hmid : u₀ ≡ β (h + 1) [MOD d] := by
    simpa only [u₀, add_zero] using (Nat.ModEq.refl (β (h + 1))).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d (B + 1)))
  obtain ⟨u, hu, humid, huhigh⟩ : ∃ u ≥ B,
      u ≡ β (h + 1) [MOD d] ∧ ¬ u ≡ β (h + 2) [MOD 2 ^ (h + 2)] := by
    by_cases high : u₀ ≡ β (h + 2) [MOD 2 ^ (h + 2)]
    · refine ⟨u₀ + d, by omega, ?_, ?_⟩
      · simpa only [add_zero] using hmid.add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d))
      · intro hshift
        have hEq : u₀ + d ≡ u₀ + 0 [MOD 2 ^ (h + 2)] := by
          simpa only [add_zero] using hshift.trans high.symm
        have hdvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' u₀ hEq)
        have hlt : d < (2 : ℕ) ^ (h + 2) := by
          change d < 2 ^ (h + 1 + 1)
          rw [pow_succ]
          change d < d * 2
          omega
        exact (not_le_of_gt hlt) (Nat.le_of_dvd hdpos hdvd)
    · exact ⟨u₀, hu₀, hmid, high⟩
  have hgu₁ := (level₁ u (by dsimp [B] at hu; omega)).mpr humid
  have hgu₂ : ¬ h + 2 + 2 ≤ g u := fun hg =>
    huhigh ((level₂ u (by dsimp [B] at hu; omega)).mp hg)
  have hgu : g u = h + 3 := by omega
  have hlo := (level₀ u (by dsimp [B] at hu; omega)).mp (by omega)
  have hshiftLo : u + P ≡ β h [MOD 2 ^ h] := by
    simpa only [add_zero] using hlo.add (Nat.modEq_zero_iff_dvd.mpr hPsmall)
  have hshiftHi : ¬ u + P ≡ β (h + 1) [MOD d] := by
    intro h'
    have heq : u + P ≡ u + 0 [MOD d] := by
      simpa only [add_zero] using h'.trans humid.symm
    exact hPlarge (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' u heq))
  have hguP₀ := (level₀ (u + P) (by dsimp [B] at hu; omega)).mpr hshiftLo
  have hguP₁ : ¬ h + 1 + 2 ≤ g (u + P) := fun hg =>
    hshiftHi ((level₁ (u + P) (by dsimp [B] at hu; omega)).mp hg)
  have hguP : g (u + P) = h + 2 := by omega
  have hparity := period u (by dsimp [B] at hu; omega)
  rw [hguP, hgu] at hparity
  omega

end CompositePartitions
