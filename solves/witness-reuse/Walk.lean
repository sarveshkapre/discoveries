import Sound
import RiseHeights
namespace Valley
open WitnessDescent Finset
open scoped Classical
noncomputable section

def U (u : ℕ → ℤ) (n : ℕ) := ((range n).filter fun i => u (i+1) = u i+1).card
def E (u : ℕ → ℤ) (n : ℕ) := U u n - (rises u n).card

variable {u : ℕ → ℤ} {n k : ℕ}

lemma count (u : ℕ → ℤ) (n : ℕ) : (rises u n).card ≤ U u n := by
  apply card_le_card
  intro i hi
  obtain ⟨lt,up,_⟩ := mem_rises.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr lt,up⟩

lemma counts (u : ℕ → ℤ) (n : ℕ) :
    U u (n+1) = U u n + (if u (n+1) = u n+1 then 1 else 0) ∧
    (rises u (n+1)).card = (rises u n).card + (if Rise u n then 1 else 0) := by
  unfold U rises
  rw [range_add_one]
  simp [filter_insert,apply_ite Finset.card]
  split_ifs <;> simp

lemma reach (h : UnitWalk u n) : Prefix (heights u n) (U u n) (E u n) := by
  induction n with
  | zero =>
    intro m r p
    simpa [heights,E,U] using p
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    obtain ⟨hu,hw⟩ := counts u n
    have sub := count u n
    rw [heights]
    split
    · rename_i up
      rw [if_pos up] at hu
      have ok := valid h (Nat.le_succ n) (le_refl (u n))
      by_cases yes : Rise u n
      · rw [if_pos yes] at hw
        have eq : E u (n+1) = E u n + 0 := by unfold E; omega
        rw [hu,eq]
        exact advance ih ok (.inr (realizes h (by omega) yes))
      · rw [if_neg yes] at hw
        have eq : E u (n+1) = E u n + 1 := by unfold E; omega
        rw [hu,eq]
        exact advance ih ok (.inl (by omega))
    · rename_i dn
      rw [if_neg dn,add_zero] at hu
      rw [if_neg (show ¬Rise u n from fun a => dn a.1),add_zero] at hw
      simpa only [E,hu,hw] using ih

theorem transfer (h : UnitWalk u n) (size : E u n ≤ k) (bound : Bound k) :
    U u n ≤ cap k := by
  have p : Play [] (E u n) (U u n) := by simpa using reach h 0 0 (by trivial)
  by_contra! big
  exact bound (shorter (more p size) big)

lemma split_steps (h : UnitWalk u n) : U u n + (downs u 0 n).card = n := by
  rw [downs,← range_eq_Ico]
  let up := fun i => u (i+1) = u i+1
  have e : (range n).filter (fun i => u (i+1) = u i-1) = (range n).filter (fun i => ¬up i) := by
    ext i
    simp only [mem_filter,mem_range,up]
    by_cases hi : i < n
    · have := h i hi;omega
    · simp [hi]
  rw [e]
  exact (card_filter_add_card_filter_not up).trans (card_range n)

end
end Valley
#print axioms Valley.transfer
