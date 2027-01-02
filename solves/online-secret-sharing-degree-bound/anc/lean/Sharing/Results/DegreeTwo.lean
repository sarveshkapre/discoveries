import Sharing.Results.Bounds
import Sharing.General.Relative

/-! # For additive guarantees, degree two suffices

For n ≥ 7, every saving feasible at degree two is feasible for all
larger degree caps. The same statement holds under either order of
quantification. The proof does not assume an optimum is attained.
-/
namespace OnlineSharing
open Hyper PairBridge
noncomputable section
variable {n d : ℕ} [NeZero n] {δ t c : ℝ}

theorem known_of_common (h : universal n d t) : Tailored n d t := by
  intro A ha
  obtain ⟨D,pos,works⟩ := h
  exact ⟨D,pos,fun T hT _ ↦ works T hT⟩

theorem two_ceiling (hn : 5 ≤ n) (h : Tailored n 2 (2-δ)) :
    δ ≤ 1 / (2*(n:ℝ)-6) := by
  obtain ⟨E,g,low⟩ := graph_lower hn
  obtain ⟨D,hD⟩ := graph_feasible g h
  have a := low D _ hD
  unfold graphPrice at a
  linarith

/-- A family-independent policy at any higher degree already matches
the ceiling from the four-path with isolates. -/
theorem above_two (hn : 7 ≤ n) (hd : 3 ≤ d) :
    universal n d (d - 1/(2*(n:ℝ)-6)) := by
  apply attainable_mono (Degree.relative n d (by omega) (by omega))
  apply sub_le_sub_left
  have a : (7:ℝ) ≤ n := by exact_mod_cast hn
  have b : (3:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem higher (hn : 7 ≤ n) (hd : 3 ≤ d) (h : Tailored n 2 (2-δ)) :
    universal n d (d-δ) :=
  attainable_mono (above_two hn hd) (sub_le_sub_left (two_ceiling (by omega) h) _)

theorem common_iff_two (hn : 7 ≤ n) : uniform n δ ↔ universal n 2 (2-δ) := by
  refine ⟨fun h ↦ by simpa using h 2 le_rfl,fun h d hd ↦ ?_⟩
  rcases hd.eq_or_lt with rfl|lt
  · simpa using h
  exact higher hn lt (known_of_common h)

theorem known_iff_two (hn : 7 ≤ n) : Informed n δ ↔ Tailored n 2 (2-δ) := by
  refine ⟨fun h ↦ by simpa using h 2 le_rfl,fun h d hd ↦ ?_⟩
  rcases hd.eq_or_lt with rfl|lt
  · simpa using h
  exact known_of_common (higher hn lt h)

end
end OnlineSharing
