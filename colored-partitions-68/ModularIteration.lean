module

public import MatrixBounds
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace CompositePartitions

private theorem powerDividesIffValuation {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp hn

open Matrix Polynomial

private theorem map_digitPolynomial {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) : (digitPolynomial R k).map f = digitPolynomial S k := by
  change Polynomial.mapRingHom f (digitPolynomial R k) = digitPolynomial S k
  simp only [digitPolynomial, map_sum, map_pow, coe_mapRingHom, map_X]

private theorem map_quotient {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D : ℕ) (Q : R[X])
    (hQ : (1 - X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1)) :
    (1 - X) ^ 5 * Q.map f = digitPolynomial S 6 ^ (D + 1) := by
  simpa only [map_mul, map_pow, map_sub, map_one, coe_mapRingHom, map_X, map_digitPolynomial] using
    congrArg (Polynomial.mapRingHom f) hQ

private theorem map_transitionMatrix {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k d D : ℕ) (Q : R[X]) :
    f.mapMatrix (transitionMatrix k d D Q) = transitionMatrix k d D (Q.map f) := by
  ext i j
  change f ((transitionMatrix k d D Q) i j) = (transitionMatrix k d D (Q.map f)) i j
  by_cases hj : j.val ≤ k * i.val + d <;> simp [transitionMatrix, hj]

private theorem matrix_of_reduction_zero {N p D : ℕ} [NeZero N] (h : p ∣ N)
    (A : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod N))
    (ha : (ZMod.castHom h (ZMod p)).mapMatrix A = 0) :
    ∃ B : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod N), A = p • B := by
  refine ⟨fun i j => (((A i j).val / p : ℕ) : ZMod N), ?_⟩
  ext i j
  have hz : ((A i j).val : ZMod p) = 0 := by
    have hentry := congrArg (fun M : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod p) =>
      M i j) ha
    change ZMod.castHom h (ZMod p) (A i j) = 0 at hentry
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hentry
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  change A i j = p • (((A i j).val / p : ℕ) : ZMod N)
  rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv, ZMod.natCast_zmod_val]

/-- Uniform nilpotence modulo three for the digit-two operator. -/
theorem three_matrix_divisible {N : ℕ} [NeZero N] (hN : 3 ∣ N)
    (D : ℕ) (Q : (ZMod N)[X])
    (hQ : (1 - X) ^ 5 * Q = digitPolynomial (ZMod N) 6 ^ (D + 1)) :
    ∃ C : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod N),
      (transitionMatrix 6 2 D Q) ^ (D + 2) = (3 : ℕ) • C := by
  let ψ := ZMod.castHom hN (ZMod 3)
  apply matrix_of_reduction_zero hN
  rw [map_pow, map_transitionMatrix]
  exact three_power_zero D _ (map_quotient ψ D Q hQ)

/-- Period four after reduction modulo two. Squaring the difference gives
divisibility by four for the shift by eight. -/
theorem two_matrix_divisible {N : ℕ} [NeZero N] (hN : 2 ∣ N)
    (D : ℕ) (Q : (ZMod N)[X])
    (hQ : (1 - X) ^ 5 * Q = digitPolynomial (ZMod N) 6 ^ (D + 1)) :
    ∃ C : Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod N),
      ((transitionMatrix 6 2 D Q) ^ 8 - 1) * (transitionMatrix 6 2 D Q) ^ (2 * (D + 2)) =
        (4 : ℕ) • C := by
  let T := transitionMatrix 6 2 D Q
  let L := D + 2
  let W := T ^ 4 - 1
  let ψ := ZMod.castHom hN (ZMod 2)
  obtain ⟨B, hB⟩ : ∃ B, W * T ^ L = (2 : ℕ) • B := by
    apply matrix_of_reduction_zero hN
    change ψ.mapMatrix ((T ^ 4 - 1) * T ^ L) = 0
    simp only [map_mul, map_sub, map_one, map_pow, T, map_transitionMatrix, L]
    rw [sub_mul, one_mul, ← pow_add, show 4 + (D + 2) = D + 6 by omega,
      two_power_period D _ (map_quotient ψ D Q hQ), sub_self]
  have hW : T ^ 8 - 1 = W ^ 2 + (2 : ℕ) • W := by
    unfold W
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    noncomm_ring
  have hcommute : Commute W (T ^ L) :=
    (((Commute.refl T).pow_right 4).sub_right (Commute.one_right T)).symm.pow_right L
  refine ⟨B * B + B * T ^ L, ?_⟩
  change (T ^ 8 - 1) * T ^ (2 * L) = _
  rw [hW, Nat.mul_comm 2 L, pow_mul, add_mul, ← hcommute.mul_pow, hB, smul_pow,
    pow_two (T ^ L), smul_mul_assoc, ← mul_assoc W, hB, smul_mul_assoc, ← mul_smul]
  norm_num [smul_add, pow_two]

private def evalMatrix {R : Type*} [Ring R] {D : ℕ} (v : Fin (D + 1) → R) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) R →+ R where
  toFun A := (A *ᵥ v) 0
  map_zero' := by simp
  map_add' A B := by simp [add_mulVec]

private theorem extends_from_time {R : Type*} [Ring R] (T K : R) (s t q : ℕ)
    (ht : s ≤ t) (h : ∃ A : R, K * T ^ s = q • A) :
    ∃ B : R, K * T ^ t = q • B := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨A * T ^ u, ?_⟩
  rw [pow_add, ← mul_assoc, hA, smul_mul_assoc]

theorem repeatedCount_three_tail (r : ℕ) (hr : 1 ≤ r)
    (t : ℕ) (ht : r * (r + 5) ≤ t) : 3 ^ r ∣ repeatedCount t := by
  let D := r + 3
  let R := ZMod (6 ^ r)
  have modulusPos : NeZero (6 ^ r) := ⟨by positivity⟩
  obtain ⟨Q, hQdeg, hQeq⟩ := exists_transition_polynomial 6 1 r D (by decide) hr (by omega)
  have hQ : (1 - X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1) := hQeq
  let T := transitionMatrix 6 2 D Q
  let ψ := ZMod.castHom (pow_dvd_pow_of_dvd (by decide : 3 ∣ 6) r) (ZMod (3 ^ r))
  obtain ⟨B, hB⟩ : ∃ B, T ^ (D + 2) = (3 : ℕ) • B :=
    three_matrix_divisible ((by decide : 3 ∣ 6).trans (dvd_pow_self 6 (by omega : r ≠ 0)))
      D Q hQ
  obtain ⟨C, hC⟩ : ∃ C, T ^ t = (3 ^ r : ℕ) • C := by
    have ht' : (D + 2) * r ≤ t := by
      simpa only [D, show r + 3 + 2 = r + 5 by omega, Nat.mul_comm (r + 5) r] using ht
    obtain ⟨C, hC⟩ := extends_from_time T 1 _ t (3 ^ r) ht'
      ⟨B ^ r, by rw [one_mul, pow_mul, hB, smul_pow]⟩
    exact ⟨C, by simpa only [one_mul] using hC⟩
  have hc : (repeatedCount t : R) = (T ^ t *ᵥ coefficientVector D ((1 - X) ^ D)) 0 :=
    repeatedCount_matrix D Q hQdeg hQ t
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hobs := congrArg ψ hc
  rw [map_natCast, hC, smul_mulVec, Pi.smul_apply, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul] at hobs
  exact hobs

theorem repeatedCount_seed_progressions (j : ℕ) :
    (repeatedCount (16 + 16 * j) : ZMod 8) = 4 ∧
      (repeatedCount (24 + 16 * j) : ZMod 8) = 0 := by
  induction j with
  | zero => simpa using eight_count_seed
  | succ j ih =>
      rw [show 16 + 16 * (j + 1) = (16 + 16 * j) + 16 by omega,
        show 24 + 16 * (j + 1) = (24 + 16 * j) + 16 by omega,
        eight_count_period _ (by omega), eight_count_period _ (by omega)]
      exact ih

theorem repeatedCount_step8 (t : ℕ) (ht : 16 ≤ t) (hdiv : 8 ∣ t) :
    repeatedCount (t + 8) ≡ repeatedCount t + 4 [MOD 8] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
  obtain ⟨j, rfl⟩ := hdiv
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ j)
  obtain h | h := Nat.even_or_odd i
  · obtain ⟨a, ha⟩ := h
    rw [show 8 * (2 + i) = 16 + 16 * a by omega,
      show 16 + 16 * a + 8 = 24 + 16 * a by omega,
      (repeatedCount_seed_progressions a).1, (repeatedCount_seed_progressions a).2]
    decide
  · obtain ⟨a, ha⟩ := h
    rw [show 8 * (2 + i) = 24 + 16 * a by omega,
      show 24 + 16 * a + 8 = 16 + 16 * (a + 1) by omega,
      (repeatedCount_seed_progressions a).2, (repeatedCount_seed_progressions (a + 1)).1]
    decide

/-- The index with more repeated digits either maintains or flips precisely the next bit. -/
theorem repeatedCount_bit_shift (r s t : ℕ) (hs : s + 3 ≤ r)
    (ht : (2 * (r + 5)) * 2 ^ s ≤ t) (ht₀ : 16 ≤ t) (hdiv : 8 ∣ t) :
    repeatedCount (t + 8 * 2 ^ s) ≡ repeatedCount t + 2 ^ (s + 2) [MOD 2 ^ (s + 3)] := by
  let D := r + 3
  let R := ZMod (6 ^ r)
  have modulusPos : NeZero (6 ^ r) := ⟨by positivity⟩
  obtain ⟨Q, hQdeg, hQeq⟩ := exists_transition_polynomial 6 1 r D (by decide) (by omega) (by omega)
  have hQ : (1 - X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1) := hQeq
  let T := transitionMatrix 6 2 D Q
  let K := ((T ^ 8) ^ (2 ^ s) - 1) - (2 ^ s : ℕ) • (T ^ 8 - 1)
  have h2 : 2 ∣ 6 ^ r := (by decide : 2 ∣ 6).trans (dvd_pow_self 6 (by omega : r ≠ 0))
  have hW : ∃ C, (T ^ 8 - 1) * T ^ (2 * (D + 2)) = (4 : ℕ) • C :=
    two_matrix_divisible h2 D Q hQ
  obtain ⟨_, E, _, hE⟩ := power_congruence T (2 * (D + 2)) hW s
  have ht' : (2 * (D + 2)) * 2 ^ s ≤ t := by
    simpa only [D, show r + 3 + 2 = r + 5 by omega] using ht
  obtain ⟨C, hC⟩ := extends_from_time T K _ t (2 ^ (s + 3)) ht' ⟨E, hE⟩
  have he : K * T ^ t =
      T ^ (t + 8 * 2 ^ s) - T ^ t - (2 ^ s : ℕ) • (T ^ (t + 8) - T ^ t) := by
    unfold K
    simp only [sub_mul, one_mul, smul_mul_assoc, ← pow_mul, ← pow_add,
      Nat.add_comm (8 * 2 ^ s) t, Nat.add_comm 8 t]
  let v := coefficientVector D ((1 - X : R[X]) ^ D)
  have hobs (j : ℕ) : evalMatrix v (T ^ j) = (repeatedCount j : R) :=
    (repeatedCount_matrix D Q hQdeg hQ j).symm
  let q := (2 : ℕ) ^ (s + 3)
  have hq : q ∣ 6 ^ r := (pow_dvd_pow _ hs).trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) r)
  let ψ := ZMod.castHom hq (ZMod q)
  have hmat := congrArg (ψ.toAddMonoidHom.comp (evalMatrix v)) (he.symm.trans hC)
  rw [map_sub, map_sub, map_nsmul, map_sub, map_nsmul] at hmat
  have hcast (i : ℕ) : ψ.toAddMonoidHom (i : R) = (i : ZMod q) := map_natCast ψ i
  simp only [AddMonoidHom.comp_apply, hobs, hcast] at hmat
  rw [show (2 ^ (s + 3) : ℕ) = q by rfl, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul] at hmat
  have hstep := (repeatedCount_step8 t ht₀ hdiv).mul_left' (2 ^ s)
  have hstep' : (2 ^ s * repeatedCount (t + 8)) ≡
      (2 ^ s * (repeatedCount t + 4)) [MOD q] := by
    simpa only [q, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add] using hstep
  have hscaled := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hstep'
  simp only [Nat.cast_mul, Nat.cast_add] at hscaled
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_add, show (2 ^ (s + 2) : ℕ) = 2 ^ s * 4 by rw [pow_add]; rfl, Nat.cast_mul]
  linear_combination hmat + hscaled

theorem baseSixOne_unbounded : ∀ r : ℕ, ∃ t > 0, 6 ^ r ∣ repeatedCount t := by
  intro r
  let a := r
  let n := a + 2
  let t₀ := 16 * ((2 * (n + 5)) * 2 ^ n + n * (n + 5) + 1)
  have ht0 : 16 ≤ t₀ := by dsimp [t₀]; omega
  have hlow3 : n * (n + 5) ≤ t₀ := by dsimp [t₀]; omega
  have hseed : 4 ∣ repeatedCount t₀ := by
    have hh : (repeatedCount t₀ : ZMod 8) = 4 := by
      unfold t₀
      rw [mul_add, mul_one, add_comm]
      exact (repeatedCount_seed_progressions _).1
    have hmod := (ZMod.natCast_eq_natCast_iff (repeatedCount t₀) 4 8).mp (by simpa using hh)
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (by decide : 4 ∣ 8)).trans (by decide))
  obtain ⟨t, ht, hfinal⟩ := lift_six_power repeatedCount a t₀ hseed
    (fun t ht => repeatedCount_three_tail n (by dsimp [n]; omega) t (hlow3.trans ht))
    (fun s hs t ht hres => repeatedCount_bit_shift n s t (by dsimp [n]; omega)
      (by
        have hp : (2 : ℕ) ^ s ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
        apply (Nat.mul_le_mul_left (2 * (n + 5)) hp).trans (le_trans ?_ ht)
        dsimp [t₀]
        omega)
      (ht0.trans ht)
      (Nat.dvd_of_mod_eq_zero (by rw [hres]; simp [t₀, Nat.mul_mod] : t % 8 = 0)))
  exact ⟨t, by omega, (pow_dvd_pow 6 (by dsimp [a]; omega)).trans hfinal⟩

/-- Part (1) of Ulas–Żmija 6.8 at base six and parameter one. -/
theorem baseSixOne_valuation_unbounded (r : ℕ) :
    ∃ n > 0, r ≤ padicValNat 6 (count 6 (Nat.le_add_right 2 4) 1 n) := by
  obtain ⟨t, ht, hdiv⟩ := baseSixOne_unbounded r
  have hn : 0 < repeatedTwo t := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp [repeatedTwo]
  have hpos := count_positive 6 (by decide) 1 (repeatedTwo t) (by decide)
  exact ⟨repeatedTwo t, hn, (powerDividesIffValuation (by decide : 6 ≠ 1) hpos.ne').mp hdiv⟩

end CompositePartitions
