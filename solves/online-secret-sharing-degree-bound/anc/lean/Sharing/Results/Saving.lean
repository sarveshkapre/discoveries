import Sharing.Sharp.Optimal
import Sharing.General.Relative
import Sharing.General.Price
import Sharing.Path.Tailored
import Sharing.Copy.TripleBarrier

/-! # The uniform upper bound with one visible triple -/

namespace OnlineSharing
open Hyper ThreeGroups
noncomputable section

open PairBridge

/-- Guaranteed additive saving when only the size and degree cap are known. -/
def universalSaving (n : ℕ) [NeZero n] : ℝ := sSup {δ | uniform n δ}

/-- Guaranteed additive saving when a policy may depend on the family. -/
def informedSaving (n : ℕ) [NeZero n] : ℝ := sSup {δ | Informed n δ}

theorem attainable_mono {n d : ℕ} [NeZero n] {t c : ℝ} (h : universal n d t) (le : t ≤ c) :
    universal n d c := by
  obtain ⟨D,pos,works⟩ := h
  refine ⟨D,pos,fun T hT ↦ ⟨(works T hT).1,fun v ↦ ?_⟩⟩
  exact ((works T hT).2 v).trans (mul_le_mul_of_nonneg_right le pos.le)

/-- A common policy with the sharp linear saving at degree two. For larger
caps the two-dimensional construction already supplies enough. -/
theorem attainable {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    uniform n (1 / (2 * (n:ℝ) - 4)) := by
  intro d hd
  rcases hd.eq_or_lt with rfl|lt
  · simpa using Incidence.achievable n (by omega)
  apply attainable_mono (Degree.relative n d (by omega) (by omega))
  apply sub_le_sub_left
  have a : (4:ℝ) ≤ n := by exact_mod_cast hn
  have b : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem informed_high {n : ℕ} [NeZero n] (hn : 4 ≤ n) {δ : ℝ} (h : Informed n δ) :
    δ ≤ 1 / (2 * (n:ℝ) - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
  rw [Nat.cast_add, Nat.cast_ofNat, show 2 * ((m:ℝ) + 4) - 6 = 2*m + 2 by ring]
  exact informed_cap m h

/-- A matching first-order bound in the two models, starting at n = 4. -/
theorem bounds {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    1 / (2 * (n:ℝ) - 4) ≤ universalSaving n ∧
    universalSaving n ≤ informedSaving n ∧
    informedSaving n ≤ 1 / (2 * (n:ℝ) - 6) := by
  have cap : ∀ δ ∈ {δ | Informed n δ}, δ ≤ 1 / (2 * (n:ℝ) - 6) :=
    fun _ h ↦ informed_high hn h
  have ok := attainable (n := n) (by omega)
  refine ⟨le_csSup ?_ ok, ?_, csSup_le ⟨_, informed_of_uniform ok⟩ cap⟩
  · exact ⟨_, fun δ h ↦ cap δ (informed_of_uniform h)⟩
  exact csSup_le ⟨_, ok⟩ fun _ h ↦
    le_csSup ⟨_, fun δ hδ ↦ cap δ hδ⟩ (informed_of_uniform h)

theorem triple_cap {n : ℕ} [NeZero n] (hn : 5 ≤ n) {δ : ℝ}
    (ok : universal n 2 (2-δ)) : δ ≤ 4 / (8 * (n:ℝ) - 23) := by
  obtain ⟨D,pos,works⟩ := ok
  exact ThreeGroups.barrier hn ⟨D,pos,fun _ shape ↦ works _ shape.1⟩

/-- Strict comparison with the graph guarantee. This first inequality
uses that the policy on all groups is fixed across families. -/
theorem universal_cap {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    universalSaving n ≤ 4 / (8 * (n:ℝ) - 23) ∧
    4 / (8 * (n:ℝ) - 23) < 1 / (2 * (n:ℝ) - 6) := by
  constructor
  · apply csSup_le ⟨_,attainable (n := n) (by omega)⟩
    intro δ a
    exact triple_cap hn (δ := δ) (by simpa using (show uniform n δ from a) 2 le_rfl)
  · have h : (5:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- At five participants, three minimal groups already require 30/17. -/
theorem triple_five {t : ℝ} (ok : Common 5 t) : 30/17 ≤ t := by
  have hi := ThreeGroups.barrier (le_refl 5) (δ:=2-t) (by simpa using ok)
  norm_num at hi
  linarith

end
end OnlineSharing
