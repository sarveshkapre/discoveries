import DuchonPrimeBlocks

namespace DuchonJacobs

open Finset Nat
open scoped Nat

/-- Product of the nonmultiples of the base in one block. -/
private def block (p k : ℕ) : ℕ :=
  ∏ j ∈ Icc 1 (p-1), (p*k+j)

private def blocks (p n : ℕ) : ℕ :=
  ∏ k ∈ range n, block p k

private theorem block_as_interval {p : ℕ} (hp : 0 < p) (k : ℕ) :
    block p k = ∏ j ∈ Ico (p*k+1) (p*(k+1)), j := by
  unfold block
  rw [Nat.mul_succ]
  apply prod_nbij (fun j => p*k+j)
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Ico.mpr (by omega)
  · intro i _ j _ hij
    change p*k+i = p*k+j at hij
    omega
  · intro j hj
    have := mem_Ico.mp hj
    refine ⟨j-p*k, mem_Icc.mpr (by omega), ?_⟩
    change p*k+(j-p*k) = j
    omega
  · intro j _
    rfl

private theorem factorial_block_step {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*(n+1)).factorial = (p*n).factorial * block p n * (p*(n+1)) := by
  let b := p*(n+1)
  have hb : b = p*n+p := Nat.mul_succ p n
  have hfirst : 1 ≤ p*n+1 := by omega
  have hsecond : p*n+1 ≤ b := by omega
  rw [block_as_interval hp, ← prod_Ico_id_eq_factorial (p*n)]
  change b.factorial = (∏ j ∈ Ico 1 (p*n+1), j) *
    (∏ j ∈ Ico (p*n+1) b, j) * b
  rw [prod_Ico_consecutive _ hfirst hsecond,
    ← prod_Ico_succ_top (f := fun j : ℕ => j) (by omega : 1 ≤ b),
    prod_Ico_id_eq_factorial]

private theorem factorial_blocks {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*n).factorial = p^n*n.factorial*blocks p n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [factorial_block_step hp, ih, factorial_succ, pow_succ]
    simp only [blocks, prod_range_succ]
    ring

private theorem block_residue {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    (block p k : ZMod (p^3)) = ((p-1).factorial : ZMod (p^3)) := by
  have h := DuchonPrimeBlocks.shift_multiple_prime_cube p hp hp5 (k : ℤ)
  rw [← Nat.cast_pow] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^3)).2 h
  push_cast at hz
  rw [sub_eq_zero] at hz
  unfold block
  have hI : Icc 1 (p-1) = Ico 1 ((p-1)+1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  have hConst : (∏ j ∈ Icc 1 (p-1), (j : ZMod (p^3))) =
      ((p-1).factorial : ZMod (p^3)) := by
    rw [← Nat.cast_prod, hI, prod_Ico_id_eq_factorial]
  rw [hConst] at hz
  simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul] using hz

private theorem blocks_residue {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    (blocks p n : ZMod (p^3)) = ((p-1).factorial : ZMod (p^3))^n := by
  simp [blocks, Nat.cast_prod, block_residue hp hp5]

private theorem normalized_choose {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (p*a+p*b).choose (p*a) * (blocks p a * blocks p b) =
      (a+b).choose a * blocks p (a+b) := by
  have big : (p*a+p*b).choose (p*a) * (p*a).factorial * (p*b).factorial =
      (p*(a+b)).factorial := by
    simpa only [add_comm (p*b) (p*a), Nat.mul_add, mul_right_comm] using
      add_choose_mul_factorial_mul_factorial (p*b) (p*a)
  have small : (a+b).factorial = (a+b).choose a * a.factorial * b.factorial := by
    simpa only [add_comm b a, mul_right_comm] using
      (add_choose_mul_factorial_mul_factorial b a).symm
  rw [factorial_blocks hp a, factorial_blocks hp b,
    factorial_blocks hp (a+b), pow_add, small] at big
  have hpos : 0 < p^a*p^b*a.factorial*b.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    _ = (p*a+p*b).choose (p*a) * (p^a*a.factorial*blocks p a) *
        (p^b*b.factorial*blocks p b) := by ring
    _ = p^a*p^b*(a+b).choose a*a.factorial*b.factorial*blocks p (a+b) := by
      rw [big]
      ring
    _ = _ := by ring

/-- First-level Jacobsthal congruence, in the form needed for the
prime coefficient of a rational Dyck-path generating series. -/
theorem choose_mod_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    (p*a+p*b).choose (p*a) ≡ (a+b).choose a [MOD p^3] := by
  let R := ZMod (p^3)
  have hb := congrArg (fun x : ℕ => (x : R)) (normalized_choose hp.pos a b)
  change (((p*a+p*b).choose (p*a) * (blocks p a * blocks p b) : ℕ) : ZMod (p^3)) =
    ((a+b).choose a * blocks p (a+b) : ℕ) at hb
  simp only [Nat.cast_mul, blocks_residue hp hp5, ← pow_add] at hb
  have hunit : IsUnit ((p-1).factorial : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).2
      (fun h => (by omega : ¬ p ≤ p-1) ((hp.dvd_factorial).1 h))
  obtain ⟨u,hu⟩ := hunit.pow (a+b)
  change (u : ZMod (p^3)) = _ at hu
  rw [← hu] at hb
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := congrArg (fun x : R => x * (↑u⁻¹ : R)) hb
  simpa [mul_assoc] using h

#print axioms choose_mod_cube

end DuchonJacobs
