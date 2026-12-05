import Mathlib

namespace CoinRepetition

/-- A pattern records which of the six first draws were successful. -/
def hits (pattern : Fin 64) : ℕ :=
  ((Finset.univ : Finset (Fin 6)).filter fun i => pattern.val.testBit i.val).card

/-- One success has one outcome and a failure has seven outcomes. -/
def firstWeight (pattern : Fin 64) : ℕ :=
  7 ^ (6 - hits pattern)

/-- At a coordinate that has already succeeded, all eight second outcomes
remain possible. At every other coordinate, exactly one gives acceptance. -/
def acceptingContinuations (pattern : Fin 64) : ℕ :=
  8 ^ hits pattern

def outsideMass (doomed : Fin 64 → Bool) : ℕ :=
  ∑ pattern, if doomed pattern then 0 else firstWeight pattern

def threshold (pattern : Fin 64) : Bool :=
  decide (hits pattern ≤ 3)

theorem thresholdCounts :
    outsideMass threshold = 778 ∧
      ∀ pattern, threshold pattern = true → acceptingContinuations pattern ≤ 512 := by
  decide +kernel

/-- Any first-round doomed set with budgets below 778 out of 8^6 would
have to exclude all flags with at least four successes. Their mass is 778. -/
theorem noSmallerDoomedSet (doomed : Fin 64 → Bool)
    (budget : ℕ) (small : budget < 778)
    (last : ∀ pattern, doomed pattern = true → acceptingContinuations pattern ≤ budget) :
    budget < outsideMass doomed := by
  refine small.trans_le ?_
  rw [← thresholdCounts.1]
  apply Finset.sum_le_sum
  intro pattern _
  by_cases h : hits pattern ≤ 3
  · simp [threshold, h]
  · have hpow : 4096 ≤ acceptingContinuations pattern := by
      unfold acceptingContinuations
      exact Nat.pow_le_pow_right (by decide : 0 < (8 : ℕ)) (show 4 ≤ hits pattern by omega)
    have hf : doomed pattern = false := by
      cases he : doomed pattern
      · rfl
      · have := last pattern he
        omega
    simp [threshold, h, hf]

#print axioms thresholdCounts
#print axioms noSmallerDoomedSet

end CoinRepetition
