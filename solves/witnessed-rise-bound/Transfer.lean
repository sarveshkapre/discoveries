import Sound
import Recaman.Dial

/- Link the two definitions of a witness and of the descent count.
The sequence, game and transfer lemmas are due to Clément Chardine.
See the pinned revision and checksums in the accompanying instructions. -/
namespace WitnessDescent
open Filter Topology Finset

theorem same_W (u : ℕ → ℤ) (N : ℕ) :
    Recaman.W u N = (rises u N).card := by
  classical
  unfold Recaman.W rises
  apply congrArg Finset.card
  ext t
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem same_D (u : ℕ → ℤ) (N : ℕ) :
    Recaman.D u N = (downs u 0 N).card := by
  classical
  unfold Recaman.D downs
  apply congrArg Finset.card
  ext t
  simp

theorem from_count
    (hw : ∀ (u : ℕ → ℤ) (N : ℕ), UnitWalk u N →
      5 * (rises u N).card ≤ 6 * (downs u 0 N).card) :
    Recaman.Dial (6 / 5) := by
  intro u hu N
  rw [same_W, same_D]
  have h := hw u N (fun i _ => hu i)
  have h' : (5 : ℝ) * (rises u N).card ≤ 6 * (downs u 0 N).card := by
    exact_mod_cast h
  linarith

theorem bounds_from_dial (h : Recaman.Dial (6 / 5)) :
    Recaman.ρ ≤ 1 / 11 ∧ Recaman.EvLe (fun n => Recaman.a n) 2 (1 / 22) := by
  constructor
  · convert Recaman.ρ_le_of_dial (c := 6 / 5) (by norm_num) h using 1
    norm_num
  · convert Recaman.growth_of_dial (c := 6 / 5) (by norm_num) h using 1
    norm_num

/-- Directed bounds for the number of subtractions. -/
theorem proportion_from_growth
    (hg : Recaman.EvLe (fun n => Recaman.a n) 2 (1 / 22)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (5 / 11 - ε) * N ≤ (Recaman.S N : ℝ) ∧ (Recaman.S N : ℝ) ≤ (1 / 2) * N := by
  have h := Recaman.balance_of_growth hg (by norm_num)
  filter_upwards [h (2 * ε) (by linarith)] with N hN
  have h0 := Recaman.β_nonneg N
  rw [Recaman.β_eq, pow_one] at hN
  rw [Recaman.β_eq] at h0
  push_cast at h0 hN
  constructor <;> linarith

#print axioms from_count
#print axioms bounds_from_dial
#print axioms proportion_from_growth
end WitnessDescent
