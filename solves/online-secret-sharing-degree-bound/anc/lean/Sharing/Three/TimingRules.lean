import Sharing.Three.Report

/-! # Every contribution on a row is fixed at its completion
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem prefix_sink (T : Family n) (l : w ≤ v) : Sink (past T v) w ↔ Sink T w := by
  simp only [Sink,seen T l]

theorem prefix_left (T : Family n) (l : w ≤ v) : left (past T v) w = left T w := by
  simp only [left,Extra.seen_first T l]

theorem prefix_right (s : Sink T w) (l : w ≤ v) : right (past T v) w = right T w := by
  simp only [right,if_pos s,if_pos ((prefix_sink T l).mpr s),second,Extra.seen_first T l,seen T l]

theorem prefix_twice (T : Family n) (l : w ≤ v) :
    Twice (past T v) w ↔ Twice T w := by
  by_cases d : Sink T w
  · have b : ¬Initial T v := fun u ↦ at_two d (u.before l)
    simp only [Twice,fixed_weak b,prefix_sink T l,FirstTriple,fixed_open b,prefix_left T l,
      prefix_right d l]
  simp [Twice,prefix_sink T l,d]

theorem prefix_scale (T : Family n) (l : last e ≤ v) :
    scale (past T v) e F = scale T e F := if_congr (prefix_twice T l) rfl rfl

theorem prefix_inside (T : Family n) (r : Tape F n) (l : last e ≤ v) :
    inside (past T v) r e = inside T r e := by
  have p : FirstTriple (past T v) e ↔ FirstTriple T e := and_congr (prefix_open T l) Iff.rfl
  have u : inner (past T v) e = inner T e := if_congr p rfl rfl
  rw [inside,inside,u]

theorem prefix_entry (z : Fin n → F) (r : Tape F n) (m : e ∈ T) (l : last e ≤ v)
    (u : i ∈ prev e) (x : ExtraKey F) : entry z (past T v) r e i x = entry z T r e i x := by
  have il := (in_prev.mp u).2.le.trans l
  by_cases a : old T i e
  case neg =>
    simp [entry,vector,rate,solo,inclined,past_old T l,a,prefix_scale T l]
  have c : ¬Initial T v := fun k ↦ old_after m a (k.before l)
  have k : Mated (past T v) i ↔ Mated T i := by simp only [Mated,fixed_pair c]
  have b : Tall (past T v) i ↔ Tall T i := by
    simp only [Tall,prefix_initial T il,fixed_pair c]
  have ts : tilt (past T v) r i = tilt T r i := by
    unfold tilt
    rw [if_congr (prefix_initial T il) rfl rfl, if_congr k rfl rfl, fixed_mate c,
      prefix_clock c,prefix_book T r il,prefix_book T r il]
  have sp : spare (past T v) r i = spare T r i := by
    unfold spare
    rw [if_congr (prefix_initial T il) rfl rfl,prefix_clock c,prefix_book T r il]
  rw [entry,entry,ts,sp]
  apply Prod.ext
  · exact if_congr (and_congr (past_old T l _) b) rfl rfl
  change vector z (past T v) e i x.2 _ = vector z T e i x.2 _
  unfold vector
  rw [prefix_scale T l]
  apply congrArg₂ (· + ·) rfl
  exact if_congr (and_congr (past_old T l _) (not_congr (fixed_weak c))) rfl rfl

end
end Three
