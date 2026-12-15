import Converse
import Slope
import Exhaustion

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

variable {K : ℕ}

theorem bounded (h : UnitWalk u N) (hi : K ≤ 38) :
    (selected (Short u K) N).card ≤ (downs u 0 N).card := by
  have nn := safe_nonneg completed h (fun _ _ m => m.1) (certificate h hi)
  unfold balance at nn
  omega

/-- Complete equality characterization, including the empty walk. -/
theorem sharp_iff (h : UnitWalk u N) (lo : 7 ≤ K) (hi : K ≤ 38) :
    (selected (Short u K) N).card = (downs u 0 N).card ↔ Sharp u N := by
  constructor
  · exact fun eq => classify completed h (fun _ _ m => m.1) (certificate h hi) eq.ge
  · intro p
    have le := enough p lo
    have := bounded h hi
    unfold balance at le
    omega

theorem sharp_full (h : UnitWalk u N) (p : Sharp u N) :
    (rises u N).card = (downs u 0 N).card := by
  rw [full_inside h p]
  exact (sharp_iff h le_rfl (by decide)).mpr p

def exceptional (u : ℕ → ℤ) (N K : ℕ) :=
  rises u N \ selected (Short u K) N

theorem exact_split (u : ℕ → ℤ) (N K : ℕ) :
    (exceptional u N K).card + (selected (Short u K) N).card = (rises u N).card := by
  apply card_sdiff_add_card_eq_card
  intro i hi
  obtain ⟨lt,up,a,hw,_⟩ := mem_filter.mp hi
  exact mem_rises.mpr ⟨mem_range.mp lt,up,a,hw⟩

theorem two_exceptions (h : UnitWalk u N) (hi : K ≤ 38)
    (bad : (downs u 0 N).card < (rises u N).card) : 2 ≤ (exceptional u N K).card := by
  have split := exact_split u N K
  by_contra! le
  have sh := classify completed h (fun _ _ m => m.1) (certificate h hi) (by omega)
  have := sharp_full h sh
  omega

theorem one_exception (h : UnitWalk u N) (size : (exceptional u N 38).card ≤ 1) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  have := two_exceptions h (K:=38) le_rfl bad
  omega

end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.sharp_iff
#print axioms WitnessDescent.Gate.Tight.one_exception
