import FaceTables

/-!
# The order-sixteen recurrence for Hardin’s A215193

The seven forward differences have lengths 1, 1, 2, 2, 3, 3 and 4.
Their product annihilates the size of each of the 512 intersections.
Inclusion-exclusion then gives the same annihilator for the complement.
-/

namespace AdditiveSquares

open Certificate

/-- The product of the seven differences in the order used by the source. -/
theorem expansion (a : ℕ → ℤ) (n : ℕ) :
    diff steps a n = a (n+16) -
      (2*a (n+15) + a (n+14) - 2*a (n+13) - 2*a (n+12) - 2*a (n+11) +
       5*a (n+10) + 2*a (n+9) - 2*a (n+7) - 5*a (n+6) + 2*a (n+5) +
       2*a (n+4) + 2*a (n+3) - a (n+2) - 2*a (n+1) + a n) := by
  simp only [steps, diff, Nat.add_assoc]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Each dictionary entry is checked independently of its uses. -/
theorem checked : book.checked = true := by decide +kernel

/- Keep kernel memory bounded. Each interval has its own proof, so intermediate
reductions can be discarded before checking the next interval. Counts are
uneven because systems with few equalities have much larger trees. -/
private def interval (lo hi : ℕ) : Prop :=
  allBelow (fun i => proveTree book (i + lo) 8 steps 0) (hi - lo) = true

private instance (lo hi : ℕ) : Decidable (interval lo hi) := by
  unfold interval
  infer_instance

private theorem join {lo mid hi : ℕ} (a : interval lo mid) (b : interval mid hi) :
    interval lo hi := by
  apply allBelow_iff.mpr
  intro i hi'
  by_cases h : i + lo < mid
  · exact allBelow_iff.mp a i (by omega)
  · have e := allBelow_iff.mp b (i + lo - mid) (by omega)
    rwa [Nat.sub_add_cancel (by omega : mid ≤ i + lo)] at e

private theorem initial {k : ℕ} (h : interval 0 k) :
    allBelow (fun i => proveTree book i 8 steps 0) k = true := by
  simpa only [interval, Nat.add_zero, Nat.sub_zero] using h

section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem from0 : interval 0 1 := by decide +kernel
private theorem from1 : interval 1 2 := by decide +kernel
private theorem from2 : interval 2 4 := by decide +kernel
private theorem from4 : interval 4 7 := by decide +kernel
private theorem from7 : interval 7 10 := by decide +kernel
private theorem from10 : interval 10 16 := by decide +kernel
private theorem from16 : interval 16 19 := by decide +kernel
private theorem from19 : interval 19 32 := by decide +kernel
private theorem from32 : interval 32 37 := by decide +kernel
private theorem from37 : interval 37 56 := by decide +kernel
private theorem from56 : interval 56 68 := by decide +kernel
private theorem from68 : interval 68 84 := by decide +kernel
private theorem from84 : interval 84 128 := by decide +kernel
private theorem from128 : interval 128 133 := by decide +kernel
private theorem from133 : interval 133 157 := by decide +kernel
private theorem from157 : interval 157 202 := by decide +kernel
private theorem from202 : interval 202 256 := by decide +kernel
private theorem from256 : interval 256 262 := by decide +kernel
private theorem from262 : interval 262 292 := by decide +kernel
private theorem from292 : interval 292 337 := by decide +kernel
private theorem from337 : interval 337 410 := by decide +kernel
private theorem from410 : interval 410 512 := by decide +kernel

end

/-- Each selected translation has all its required children. -/
theorem allTrees : allBelow (fun q => proveTree book q 8 steps 0) 512 = true := by
  apply initial
  exact join
    (join (join (join from0 from1) (join from2 (join from4 from7)))
      (join (join from10 (join from16 from19)) (join from32 (join from37 from56))))
    (join (join (join from68 from84) (join from128 (join from133 from157)))
      (join (join from202 (join from256 from262)) (join from292 (join from337 from410))))

theorem intersections (q : ℕ) (hq : q < 2^9) :
    Plan boxGrade (Constraints q 0) steps :=
  proveTree_sound checked (allBelow_iff.mp allTrees q hq)

theorem annihilator : Vanishes steps hardin := count_of_plans steps intersections

/-- Hardin’s empirical formula, with the source index written as `n + 16`. -/
theorem recurrence (n : ℕ) (hn : 0 < n) :
    hardin (n+16) = 2*hardin (n+15) + hardin (n+14) - 2*hardin (n+13) -
      2*hardin (n+12) - 2*hardin (n+11) + 5*hardin (n+10) + 2*hardin (n+9) -
      2*hardin (n+7) - 5*hardin (n+6) + 2*hardin (n+5) + 2*hardin (n+4) +
      2*hardin (n+3) - hardin (n+2) - 2*hardin (n+1) + hardin n := by
  have e := annihilator n hn
  rw [expansion] at e
  exact sub_eq_zero.mp e

end AdditiveSquares
