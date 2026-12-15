import Mathlib

/-! Counts of alternating paths with both endpoints fixed. -/
namespace SplitFactorials
open Nat

def paths (s M : ℕ) := ((M-1).descFactorial (s-1))^2

theorem step {s : ℕ} (hs : 3 ≤ s) : (s+1)^3 ≤ 2*s^2*(2*s+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  ring_nf
  omega

theorem central {s : ℕ} (hs : 3 ≤ s) :
    s * (s.factorial)^2 ≤ (2*s-1).factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s h ih =>
    have hi : (s+1)^3 * s.factorial^2 ≤ (2*s+1)*(2*s)*(s*s.factorial^2) := by
      calc
        _ ≤ 2*s^2*(2*s+1)*s.factorial^2 :=
          Nat.mul_le_mul_right _ (step h)
        _ = _ := by ring
    rw [show 2*(s+1)-1 = (2*s-1+1)+1 by omega, Nat.factorial_succ s,
      Nat.factorial_succ (2*s-1+1), Nat.factorial_succ (2*s-1),
      show 2*s-1+1 = 2*s by omega]
    calc
      _ = (s+1)^3*s.factorial^2 := by ring
      _ ≤ _ := hi
      _ ≤ _ := by rw [mul_assoc (2*s+1) (2*s)]; gcongr

theorem path_count {s M : ℕ} (hs : 3 ≤ s) (hM : 2*s ≤ M) :
    (2*s).factorial ≤ 2 * paths s M := by
  have h := Nat.factorial_mul_descFactorial (show s-1 ≤ 2*s-1 by omega)
  rw [show 2*s-1-(s-1) = s by omega] at h
  have a := central hs
  rw [← h,show s*s.factorial^2 = s.factorial*(s*s.factorial) by ring] at a
  have b := Nat.le_of_mul_le_mul_left a (Nat.factorial_pos s)
  have e : (2*s).factorial = (2*s)*(2*s-1).factorial := by
    simpa only [show 2*s-1+1 = 2*s by omega] using Nat.factorial_succ (2*s-1)
  rw [e,← h]
  unfold paths
  have c := Nat.descFactorial_le (s-1) (show 2*s-1 ≤ M-1 by omega)
  calc
    _ = 2*(s*s.factorial)*((2*s-1).descFactorial (s-1)) := by ring
    _ ≤ 2*((M-1).descFactorial (s-1))*((M-1).descFactorial (s-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (b.trans c)) c
    _ = _ := by ring

theorem nine : paths 4 8 = 44100 ∧ paths 4 16 = 7452900 ∧
    (8 : ℕ).factorial / 2 = 20160 ∧ (6 : ℕ).factorial = 720 := by decide

#print axioms step
#print axioms central
#print axioms path_count
#print axioms nine
end SplitFactorials
