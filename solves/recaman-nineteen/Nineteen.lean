import BoundedRecord
import CheckNine

namespace WitnessDescent
open Finset Reverse Reverse.Joint

lemma displacement {u : ℕ → ℤ} {N : ℕ} (h : UnitWalk u N) :
    u N-u 0 = (N:ℤ) - 2*D u 0 N := by
  rw [← sum_Ico_sub u (Nat.zero_le N), D,mul_sum]
  have e : (N:ℤ) = ∑ _i ∈ Ico 0 N, (1:ℤ) := by simp
  rw [e,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rcases h j (mem_Ico.mp hj).2 with hh | hh <;> unfold dropAt <;> split <;> omega

/-- For every length and every starting height ≤ 0, with free moves at
levels ≤ 1 and the witness rule at all higher levels. -/
theorem reach_nineteen {u : ℕ → ℤ} {N : ℕ} (h : UnitWalk u N)
    (hu : u 0 ≤ 0) (hf : Forced u N) (t : ℕ) (ht : t ≤ N) :
    19 * u t ≤ (t:ℤ) + 194 := by
  have hw : UnitWalk u t := fun i hi => h i (hi.trans_le ht)
  have hp : Forced u t := fun i hi => hf i (hi.trans_le ht)
  have := bounded_record hw hp hu (by decide : (0:ℤ)<9) nine_cert
  have := displacement hw
  omega

end WitnessDescent
