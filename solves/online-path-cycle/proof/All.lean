import Cases0
import Cases1
import Cases2
import Cases3
import Cases4
import Cases5
import Lower
import History

/-!
# From the checked batches to the exact cycle cost

Two facts keep the generator outside the proof. The batches exhaust the permutation list,
and each individual Boolean check is proved in the kernel. The soundness theorem then
converts those two facts into recovery and privacy for every canonical order.
-/

namespace Seven
def batches : List (List (List ℕ)) :=
  [part0, part12, part24, part36, part48, part60, part72, part84,
    part96, part108, part120, part132, part144, part156, part168, part180,
    part192, part204, part216, part228, part240, part252, part264, part276,
    part288, part300, part312, part324, part336, part348, part360, part372,
    part384, part396, part408, part420, part432, part444, part456, part468,
    part480, part492, part504, part516, part528, part540, part552, part564,
    part576, part588, part600, part612, part624, part636, part648, part660,
    part672, part684, part696, part708]

-- Reduce the equality of two lists of 720 orders.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
theorem coverage : ([0, 1, 2, 3, 4, 5] : List ℕ).permutations' = batches.flatten := by decide +kernel

-- Expand exactly the 60 batch memberships, without evaluating the checker a second time.
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
theorem allChecked : ∀ l ∈ batches, l.all (check data witness) = true := by
  simp only [batches, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    forall_const, and_true]
  exact
    ⟨done0, done12, done24, done36, done48, done60, done72, done84,
     done96, done108, done120, done132, done144, done156, done168, done180,
     done192, done204, done216, done228, done240, done252, done264, done276,
     done288, done300, done312, done324, done336, done348, done360, done372,
     done384, done396, done408, done420, done432, done444, done456, done468,
     done480, done492, done504, done516, done528, done540, done552, done564,
     done576, done588, done600, done612, done624, done636, done648, done660,
     done672, done684, done696, done708⟩

/-- Every valid seating passes the checker for the very same dealer table. -/
theorem concrete : ∀ p, valid p → Sound (code data) p := by
  intro p hp
  have h : p ∈ ([0, 1, 2, 3, 4, 5] : List ℕ).permutations' := List.mem_permutations'.mpr hp
  rw [coverage] at h
  obtain ⟨batch, hBatch, hOrder⟩ := List.mem_flatten.mp h
  have hPass := List.all_eq_true.mp (allChecked batch hBatch) p hOrder
  exact check_ok data witness p hPass

-- All 7! assignments of arrival times around the cycle, up to choice of origin.
-- The position names are rotated. The policy input is still the actual history.
theorem everySeating (xs : List ℕ) (hx : xs.Perm [0, 1, 2, 3, 4, 5, 6]) :
    ∃ p, valid p ∧ xs.IsRotated (p ++ [6]) ∧
      (run (policy (code data)) p).perfect auth := by
  obtain ⟨p, hp, r⟩ := cut xs hx
  exact ⟨p, hp, r, perfect _ _ (concrete p hp)⟩

/-- An attaining policy and the universal lower bound give a minimum. -/
theorem optimal : IsLeast {t : ℝ | feasible t} (7 / 4) :=
  ⟨upper _ concrete, fun t ht => lower t ht⟩
theorem exact_complexity : complexity = 7 / 4 := optimal.csInf_eq
end Seven
