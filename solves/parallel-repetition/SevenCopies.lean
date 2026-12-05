import Mathlib

/-!
Seven first-round flags have denominator 8^7 for their distribution. Given a
pattern with s successes, exactly 8^s of the 8^7 second-round outcomes accept.
This file checks the finite optimum against every labeling of the 128 prefixes.
-/
namespace SevenCopies

def successes (s : Fin 128) : ℕ :=
  ((Finset.univ : Finset (Fin 7)).filter fun i => s.val.testBit i.val).card

def mass (s : Fin 128) : ℕ := 7 ^ (7 - successes s)
def continuations (s : Fin 128) : ℕ := 8 ^ successes s

def outside (doomed : Fin 128 → Bool) : ℕ :=
  ∑ s, if doomed s then 0 else mass s

def threshold (s : Fin 128) : Bool := decide (successes s ≤ 4)
def forced (s : Fin 128) : Bool := decide (4 ≤ successes s)

theorem upper :
    outside threshold = 1079 ∧
    (∀ s, threshold s = true → continuations s ≤ 4096) ∧
    4096 * 512 = 8 ^ 7 := by decide +kernel

theorem forcedMass : (∑ s, if forced s then mass s else 0) = 13084 := by
  decide +kernel

theorem lower (doomed : Fin 128 → Bool) (budget : ℕ) (small : budget < 4096)
    (last : ∀ s, doomed s = true → continuations s ≤ budget) :
    budget < outside doomed := by
  have h : (∑ s, if forced s then mass s else 0) ≤ outside doomed := by
    unfold outside
    apply Finset.sum_le_sum
    intro s _
    by_cases hfour : 4 ≤ successes s
    · have hcont : 4096 ≤ continuations s := by
        unfold continuations
        exact Nat.pow_le_pow_right (by decide : 0 < (8 : ℕ)) hfour
      have hfalse : doomed s = false := by
        cases he : doomed s
        · rfl
        · have := last s he
          omega
      simp [forced, hfour, hfalse]
    · simp [forced, hfour]
  rw [forcedMass] at h
  omega

#print axioms upper
#print axioms lower
end SevenCopies
