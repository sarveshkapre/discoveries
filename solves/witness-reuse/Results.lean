import Critical
import Complete

namespace WitnessDescent.Gate
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {M : ℕ → Prop} {N : ℕ}

/-- Explicit duration form of the two marking rules. The balance is evaluated
immediately before step t. The free case requires no witness at all. -/
def limit (w : Bool) (q : ℤ) : ℕ :=
  if w then (if q ≤ 3 then 35 else if q = 4 then 39 else if q = 5 then 47 else 51)
  else (if q ≤ 3 then 31 else if q = 4 then 35 else 43)

theorem adaptive (w : Bool) (h : UnitWalk u N) (m : Marks u M N)
    (rule : ∀ t < N, M t →
      (if w then (7:ℤ) else 6) ≤ balance u M t ∨
      ∃ a, Witness u a t ∧ t-a ≤ limit w (balance u M t)) :
    (selected M N).card ≤ (downs u 0 N).card := by
  have leg : Legal w u M N := by
    refine ⟨m,?_⟩
    intro t ht hit
    rcases rule t ht hit with large|⟨a,hw,le⟩
    · left
      unfold free
      split_ifs at * <;> omega
    · right
      refine ⟨a,hw,?_⟩
      have := (duration h ht.le hw).1
      cases w <;> simp [limit,budget] at le ⊢ <;> split_ifs at le ⊢ <;> omega
  cases w
  · exact sound checked h leg
  · exact sound wide h leg

theorem window38 (h : UnitWalk u N) :
    (selected (Short u 38) N).card ≤ (downs u 0 N).card :=
  sound wide h (legal_short (w:=true) h)

theorem window_bound {K : ℕ} (h : UnitWalk u N) (hk : K ≤ 38) :
    (selected (Short u K) N).card ≤ (downs u 0 N).card := by
  refine le_trans (card_le_card ?_) (window38 h)
  intro t ht
  obtain ⟨lt,r,a,hw,ha⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨lt,r,a,hw,by omega⟩

theorem critical_window (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) : Critical u N :=
  locate wide h bad

theorem small (h : UnitWalk u N) (size : N ≤ 39 ∨ (downs u 0 N).card ≤ 18) :
    (rises u N).card ≤ (downs u 0 N).card := by
  by_contra! bad
  have := size_of_critical (critical_window h bad)
  omega
end
end WitnessDescent.Gate
