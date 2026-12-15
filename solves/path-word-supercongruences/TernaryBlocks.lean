import TernaryValuation
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! The relative factorial block congruence at the exceptional prime three. -/

namespace DeBruijnTernary

open Finset

private theorem prime_three : Nat.Prime 3 := by decide

private def unitIndices (q : ℕ) : Finset ℕ := (range q).filter fun i => ¬3 ∣ i

private theorem mem_unitIndices {q i : ℕ} :
    i ∈ unitIndices q ↔ i < q ∧ ¬3 ∣ i := by simp [unitIndices]

private theorem sum_units_inv_sq (t : ℕ) (ht : 0 < t) :
    let R := ZMod (3 ^ t)
    (3 : R) * ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R) ^ 2) = 0 := by
  dsimp
  let R := ZMod (3 ^ t)
  have htwo : IsUnit (2 : R) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow prime_three ht).2 (by decide)
  let v : Rˣ := htwo.unit
  have hv : (v : R) = 2 := htwo.unit_spec
  let f : Rˣ → R := fun u => ((u : R) ^ 2)
  have hchange : (∑ u : Rˣ, f (v * u)) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.mulLeft v) (by simp) (fun _ _ => rfl)
  simp only [f, Units.val_mul, hv, mul_pow, ← mul_sum] at hchange
  have h : (3 : R) * ∑ u : Rˣ, f u = 0 := by
    linear_combination hchange
  have hinv : (∑ u : Rˣ, f u⁻¹) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.inv (Rˣ)) (by simp) (fun _ _ => rfl)
  rw [← hinv] at h
  exact h

private theorem sum_unitIndices_inv_sq (t : ℕ) (ht : 0 < t) :
    (3 : ZMod (3 ^ t)) * ∑ i ∈ unitIndices (3 ^ t), ((i : ZMod (3 ^ t))⁻¹) ^ 2 = 0 := by
  let q := 3 ^ t
  let R := ZMod q
  have : NeZero q := ⟨pow_ne_zero _ (by decide)⟩
  let unitAt (u : Rˣ) : ℕ := ((u : R)).val
  have hsum : (∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2) =
      ∑ i ∈ unitIndices q, ((i : R)⁻¹)^2 := by
    apply sum_nbij unitAt
    · intro u _
      apply mem_unitIndices.mpr
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow prime_three ht).1 (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit)
    · intro u _ v _ huv
      apply Units.ext
      change unitAt u = unitAt v at huv
      have hcast := congrArg (fun k : ℕ => (k : R)) huv
      change ((↑((u : R)).val : R)) = ((↑((v : R)).val : R)) at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    · intro i hi
      obtain ⟨hin, hi3⟩ := mem_unitIndices.mp hi
      have hunit : IsUnit (i : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow prime_three ht).2 hi3
      refine ⟨hunit.unit, mem_univ _, ?_⟩
      simp only [unitAt, hunit.unit_spec, ZMod.val_natCast_of_lt hin]
    · intro u _
      change ((u⁻¹ : Rˣ) : R)^2 = ((↑((u : R)).val : R)⁻¹)^2
      rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  change (3 : R) * ∑ i ∈ unitIndices q, ((i : R)⁻¹)^2 = 0
  rw [← hsum]
  exact sum_units_inv_sq t ht

private theorem prod_one_add_of_square_zero {R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (x : R) (hx : x^2 = 0) :
    ∏ i ∈ s, (1 + x * a i) = 1 + x * ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, sum_cons, ih]
    linear_combination (a i * ∑ j ∈ s, a j) * hx


private theorem unitIndices_complement {q i : ℕ} (hq : 3 ∣ q) (hi : i ∈ unitIndices q) :
    q - i ∈ unitIndices q := by
  rw [mem_unitIndices] at hi ⊢
  refine ⟨by omega, ?_⟩
  intro hd
  have h := Nat.dvd_sub hq hd
  have he : q - (q - i) = i := by omega
  exact hi.2 (he ▸ h)

private theorem prod_unitIndices_complement {R : Type*} [CommMonoid R]
    {q : ℕ} (hq : 3 ∣ q) (f : ℕ → R) :
    ∏ i ∈ unitIndices q, f (q - i) = ∏ i ∈ unitIndices q, f i := by
  apply prod_nbij (q - ·)
  · exact fun _ => unitIndices_complement hq
  · intro i hi j hj he
    have hi' := (mem_unitIndices.mp hi).1
    have hj' := (mem_unitIndices.mp hj).1
    change q - i = q - j at he
    omega
  · intro i hi
    exact ⟨q - i, unitIndices_complement hq hi, by
      have := (mem_unitIndices.mp hi).1
      change q - (q - i) = i
      omega⟩
  · intro _ _
    rfl

private def unitBlock (q k : ℕ) : ℕ := ∏ i ∈ unitIndices q, (i + k*q)

private theorem not_dvd_unitBlock {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    ¬3 ∣ unitBlock q k := by
  unfold unitBlock
  intro hd
  obtain ⟨i, hi, hid⟩ := (prime_three.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_unitIndices.mp hi).2
    ((Nat.dvd_add_iff_left (m := i) (hq.mul_left k)).2 hid)

private theorem inv_castHom {n m : ℕ} (hm : m ∣ n) {x : ZMod n} (hx : IsUnit x) :
    ZMod.castHom hm (ZMod m) x⁻¹ = (ZMod.castHom hm (ZMod m) x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  let f := ZMod.castHom hm (ZMod m)
  change f ((u : ZMod n)⁻¹) = (f ↑u)⁻¹
  rw [ZMod.inv_coe_unit]
  change ((Units.map f.toMonoidHom u)⁻¹ : (ZMod m)ˣ).val =
    ((Units.map f.toMonoidHom u).val)⁻¹
  rw [ZMod.inv_coe_unit]

private theorem mul_shift_block_squares (t k : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (unitBlock q k : R)^2 = (unitBlock q 0 : R)^2 := by
  dsimp
  let q := 3 ^ (t + 1)
  let m := 3 ^ (3*t + 2)
  let R := ZMod m
  let Q := ZMod q
  have qthree : 3 ∣ q := by simp [q, pow_succ]
  have hqm : q ∣ m := pow_dvd_pow 3 (by omega)
  let reduce : R →+* Q := ZMod.castHom hqm Q
  let a : ℕ → R := fun i => (i : R) * ((q - i : ℕ) : R)
  let S : R := ∑ i ∈ unitIndices q, (a i)⁻¹
  have ha : ∀ i ∈ unitIndices q, IsUnit (a i) := by
    intro i hi
    have hn := (mem_unitIndices.mp hi).2
    have hn' := (mem_unitIndices.mp (unitIndices_complement qthree hi)).2
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow prime_three (by omega)).2 hn).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow prime_three (by omega)).2 hn')
  have hreduce : reduce S = -∑ i ∈ unitIndices q, ((i : Q)⁻¹)^2 := by
    rw [show S = ∑ i ∈ unitIndices q, (a i)⁻¹ from rfl, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hiq := (mem_unitIndices.mp hi).1
    have hcomp : ((q - i : ℕ) : Q) = -(i : Q) := by
      rw [Nat.cast_sub hiq.le, ZMod.natCast_self, zero_sub]
    have himul : (i : Q) * (i : Q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow
        prime_three (Nat.succ_pos _)).2 (mem_unitIndices.mp hi).2)
    change ZMod.castHom hqm Q (a i)⁻¹ = _
    rw [inv_castHom hqm (ha i hi)]
    unfold a
    rw [map_mul, map_natCast, map_natCast, hcomp]
    apply (ZMod.inv_eq_of_mul_eq_one q _ _)
    calc
      _ = ((i : Q) * (i : Q)⁻¹)^2 := by ring
      _ = 1 := by rw [himul, one_pow]
  have hredThree : (3 : Q) * reduce S = 0 := by
    rw [hreduce, mul_neg, sum_unitIndices_inv_sq t.succ (Nat.succ_pos _), neg_zero]
  have : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
  have hv : ((S.val : ℕ) : R) = S := ZMod.natCast_zmod_val S
  have hdiv : q ∣ 3 * S.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hr : reduce S = (S.val : Q) := by
      calc
        reduce S = reduce (S.val : R) := congrArg reduce hv.symm
        _ = _ := map_natCast reduce _
    rwa [← hr]
  have hvsub : 3 ^ t ∣ S.val := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    simpa only [q, pow_succ', Nat.succ_eq_add_one] using hdiv
  have hsqS : (q : R)^2 * S = 0 := by
    rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    have hm : m = q^2 * 3^t := by
      dsimp [m, q]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    obtain ⟨v, he⟩ := hvsub
    refine ⟨v, ?_⟩
    calc
      q ^ 2 * S.val = q ^ 2 * (3 ^ t * v) := congrArg (fun z => q^2 * z) he
      _ = (q ^ 2 * 3 ^ t) * v := by ring
      _ = m * v := congrArg (fun z => z * v) hm.symm
  let x : R := (q : R)^2 * (k : R) * ((k : R) + 1)
  have hx2 : x^2 = 0 := by
    have hpow : (q : R)^4 = 0 := by
      rw [← Nat.cast_pow]
      apply (ZMod.natCast_eq_zero_iff _ _).2
      change 3 ^ (3*t+2) ∣ (3 ^ (t+1))^4
      rw [← pow_mul]
      exact pow_dvd_pow 3 (by omega)
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1))^2 * hpow
  have hxS : x * S = 0 := by
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1)) * hsqS
  have hblock (j : ℕ) : (unitBlock q j : R)^2 =
      ∏ i ∈ unitIndices q, ((i : R) + (j : R) * (q : R)) *
        (((q-i : ℕ) : R) + (j : R) * (q : R)) := by
    have hcast : (unitBlock q j : R) =
        ∏ i ∈ unitIndices q, ((i : R) + (j : R) * (q : R)) := by
      unfold unitBlock
      rw [Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hcast, pow_two, prod_mul_distrib]
    rw [prod_unitIndices_complement qthree (fun i => (i : R) + (j : R) * (q : R))]
  change (unitBlock q k : R)^2 = (unitBlock q 0 : R)^2
  rw [hblock, hblock]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ unitIndices q, a i * (1 + x * (a i)⁻¹) := by
      apply prod_congr rfl
      intro i hi
      have hadd : ((q-i : ℕ) : R) + (i : R) = (q : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (mem_unitIndices.mp hi).1.le]
      have hu := ZMod.mul_inv_of_unit (a i) (ha i hi)
      dsimp [a, x] at *
      linear_combination ((k : R) * (q : R)) * hadd -
        ((q : R)^2 * (k : R) * ((k : R) + 1)) * hu
    _ = _ := by rw [prod_mul_distrib, prod_one_add_of_square_zero _ _ _ hx2, hxS, add_zero, mul_one]

private theorem cast_unitBlock_step (t k : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (unitBlock q k : R) = (unitBlock q 0 : R) := by
  dsimp
  let q := 3 ^ (t + 1)
  let m := 3 ^ (3*t + 2)
  let R := ZMod m
  have hq : 3 ∣ q := by simp [q, pow_succ]
  have hmod3 : (unitBlock q k : ZMod 3) = (unitBlock q 0 : ZMod 3) := by
    unfold unitBlock
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    have hz : (q : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [hz]
    simp
  have hsum : IsUnit ((unitBlock q k : R) + (unitBlock q 0 : R)) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow prime_three (by omega)).2
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rw [hmod3, ← two_mul] at hz
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨prime_three⟩
    have hz' := (mul_eq_zero.mp hz).resolve_left htwo
    exact not_dvd_unitBlock hq 0 ((ZMod.natCast_eq_zero_iff _ _).1 hz')
  have he := mul_shift_block_squares t k
  change (unitBlock q k : R) = (unitBlock q 0 : R)
  have hz : ((unitBlock q k : R) - (unitBlock q 0 : R)) *
      ((unitBlock q k : R) + (unitBlock q 0 : R)) = 0 := by
    change (unitBlock q k : R)^2 = (unitBlock q 0 : R)^2 at he
    linear_combination he
  exact sub_eq_zero.mp (hsum.mul_right_cancel (hz.trans (zero_mul _).symm))

private def unitBlocks (q n : ℕ) : ℕ :=
  ∏ k ∈ range n, unitBlock q k

private theorem cast_unitBlocks (t n : ℕ) :
    let q := 3 ^ (t + 1)
    let R := ZMod (3 ^ (3*t + 2))
    (unitBlocks q n : R) = (unitBlock q 0 : R)^n := by
  dsimp [unitBlocks]
  rw [Nat.cast_prod]
  simp_rw [cast_unitBlock_step]
  simp

private def unitFactorial (n : ℕ) : ℕ :=
  ∏ i ∈ (range n).filter (fun i => ¬3 ∣ i), i

private theorem unitFactorial_step {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    unitFactorial (q*(k+1)) = unitFactorial (q*k) * unitBlock q k := by
  have hsplit : ((range (q*(k+1))).filter (fun i => ¬3 ∣ i)) =
      ((range (q*k)).filter (fun i => ¬3 ∣ i)) ∪
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬3 ∣ i)) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    have hle : q*k ≤ q*(k+1) := by rw [Nat.mul_succ]; omega
    omega
  have hdisj : Disjoint ((range (q*k)).filter (fun i => ¬3 ∣ i))
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬3 ∣ i)) := by
    apply disjoint_left.2
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  unfold unitFactorial
  rw [hsplit, prod_union hdisj, unitBlock]
  congr 1
  rw [Nat.mul_succ]
  apply prod_nbij (fun i => i - q*k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    apply mem_unitIndices.mpr
    refine ⟨by omega, ?_⟩
    intro hd
    have he := Nat.sub_add_cancel hi.1.1
    exact hi.2 (he ▸ Nat.dvd_add hd (hq.mul_right k))
  · intro i hi j hj he
    have hi' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hj)).1
    change i - q*k = j - q*k at he
    omega
  · intro i hi
    have hi' := mem_unitIndices.mp (Finset.mem_coe.mp hi)
    refine ⟨i+q*k, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact fun hd => hi'.2 ((Nat.dvd_add_iff_left (m := i) (hq.mul_right k)).2 hd)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    rw [mul_comm k q, Nat.sub_add_cancel hi.1.1]

private theorem unitFactorial_eq_blocks {q : ℕ} (hq : 3 ∣ q) (k : ℕ) :
    unitFactorial (q*k) = unitBlocks q k := by
  induction k with
  | zero => simp [unitFactorial, unitBlocks]
  | succ k ih =>
    rw [unitFactorial_step hq, ih]
    exact (prod_range_succ (unitBlock q) k).symm


private theorem factorial_mul_three (n : ℕ) :
    (3*n).factorial = 3^n * n.factorial * unitFactorial (3*n) := by
  induction n with
  | zero => simp [unitFactorial]
  | succ n ih =>
    rw [unitFactorial_step (dvd_refl 3) n]
    have hf : (3*(n+1)).factorial = (3*n).factorial * (3*n+1) *
        (3*n+2) * (3*(n+1)) := by
      rw [show 3*(n+1) = 3*n+2+1 by omega]
      rw [Nat.factorial_succ, show 3*n+2 = (3*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hb : unitBlock 3 n = (3*n+1)*(3*n+2) := by
      unfold unitBlock
      rw [show unitIndices 3 = {1, 2} by decide, prod_insert (by decide), prod_singleton]
      ring
    rw [hf, hb, ih, pow_succ, Nat.factorial_succ]
    ring

private theorem central_normalized (n : ℕ) :
    central (3*n) * unitFactorial (3*n)^3 =
      central n * unitFactorial (3*(3*n)) := by
  have hpow : 3^(3*n) = (3^n)^3 := by rw [← pow_mul, mul_comm]
  have h' : (3^n)^3 * (n.factorial)^3 * (central (3*n) * unitFactorial (3*n)^3) =
      (3^n)^3 * (n.factorial)^3 * (central n * unitFactorial (3*(3*n))) := by
    have he := central_mul_factorial (3*n)
    rw [factorial_mul_three (3*n)] at he
    nth_rw 1 [factorial_mul_three n] at he
    rw [← central_mul_factorial n, hpow] at he
    linear_combination he
  have hpos : 0 < (3^n)^3 * (n.factorial)^3 := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'


private theorem unitFactorial_not_dvd (n : ℕ) : ¬3 ∣ unitFactorial n := by
  unfold unitFactorial
  intro hd
  obtain ⟨i, hi, hid⟩ := (prime_three.prime.dvd_finsetProd_iff _).1 hd
  exact (mem_filter.mp hi).2 hid

private theorem unitFactorial_pos (n : ℕ) : 0 < unitFactorial n :=
  Nat.pos_of_ne_zero (fun h => unitFactorial_not_dvd n (h ▸ dvd_zero 3))

private theorem unitFactorial_three_ratio_congruence (t n : ℕ) (hn : 3^t ∣ n) :
    let R := ZMod (3^(3*t+2))
    (unitFactorial (3*(3*n)) : R) = (unitFactorial (3*n) : R)^3 := by
  obtain ⟨k, rfl⟩ := hn
  have h₁ : 3 * (3 ^ t * k) = 3^(t+1)*k := by rw [pow_succ']; ring
  have h₂ : 3 * (3^(t+1) * k) = 3^(t+1) * (3*k) := by ring
  have hq : 3 ∣ 3^(t+1) := by simp [pow_succ]
  dsimp
  rw [h₁, h₂, unitFactorial_eq_blocks hq, unitFactorial_eq_blocks hq, cast_unitBlocks, cast_unitBlocks]
  rw [← pow_mul, Nat.mul_comm k 3]

/-- Scaling the index by three preserves the relative coefficient modulo the
power given by the valuation of the index. -/
theorem relative_central_scaling (t n : ℕ) (hn : 3^t ∣ n) :
    let d := (central (3*n) : ℚ) / (central n : ℚ) - 1
    d = 0 ∨ (3*t+2 : ℤ) ≤ padicValRat 3 d := by
  dsimp
  let A := unitFactorial (3*(3*n))
  let B := unitFactorial (3*n)^3
  let M := 3^(3*t+2)
  have hB : 0 < B := pow_pos (unitFactorial_pos _) _
  have hB3 : ¬3 ∣ B := fun h =>
    unitFactorial_not_dvd _ (prime_three.dvd_of_dvd_pow h)
  have he : (central (3*n) : ℚ) / (central n : ℚ) = (A : ℚ) / (B : ℚ) := by
    apply (div_eq_div_iff (by exact_mod_cast (central_pos n).ne')
      (by exact_mod_cast hB.ne')).2
    exact_mod_cast (central_normalized n).trans (mul_comm _ _)
  have hc := unitFactorial_three_ratio_congruence t n hn
  change (A : ZMod M) = (unitFactorial (3*n) : ZMod M)^3 at hc
  rw [← Nat.cast_pow] at hc
  have hd : (M : ℤ) ∣ (A : ℤ) - (B : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    exact sub_eq_zero.mpr hc
  obtain ⟨z, hz⟩ := hd
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hf : (A : ℚ) / (B : ℚ) - 1 = (M : ℚ) * (z : ℚ) / (B : ℚ) := by
    have hzq : (A : ℚ) - (B : ℚ) = (M : ℚ) * (z : ℚ) := by exact_mod_cast hz
    rw [← hzq, sub_div, div_self hBq]
  rw [he, hf]
  by_cases hzero : z = 0
  · simp [hzero]
  · right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
    have : Fact (Nat.Prime 3) := ⟨prime_three⟩
    rw [div_eq_mul_inv, padicValRat.mul (mul_ne_zero hM hzq) (inv_ne_zero hBq),
      padicValRat.mul hM hzq, padicValRat.inv]
    have hbval : padicValRat 3 (B : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hB3, Nat.cast_zero]
    have hmval : padicValRat 3 (M : ℚ) = 3*t+2 := by
      dsimp [M]
      rw [Nat.cast_pow, padicValRat.pow]
      have hthree := padicValRat.self (p := 3) (by decide : 1 < 3)
      norm_cast at hthree ⊢
      simp [Nat.mul_comm]
    rw [hbval, hmval, padicValRat.of_int]
    omega

end DeBruijnTernary
