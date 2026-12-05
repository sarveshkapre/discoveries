import Std

namespace ConditionedPermutation

private theorem reinsert_at {α : Type} {outputs : List α} {slot : Nat}
    (inRange : slot < outputs.length) :
    (outputs.eraseIdx slot).insertIdx slot outputs[slot] = outputs := by
  induction outputs generalizing slot with
  | nil => simp at inRange
  | cons first rest ih =>
    cases slot with
    | zero => simp
    | succ index =>
      simpa using congrArg (List.cons first) (ih (slot := index) (by simpa using inRange))

theorem output_decomposition {α : Type} {target : α} {outputs : List α}
    (distinct : outputs.Nodup) (present : target ∈ outputs) :
    ∃ slot : Nat, slot < outputs.length ∧
      (outputs.eraseIdx slot).Nodup ∧ target ∉ outputs.eraseIdx slot ∧
      (outputs.eraseIdx slot).insertIdx slot target = outputs ∧
      ∀ other : Nat, outputs[other]? = some target → other = slot := by
  obtain ⟨slot, hs, hval⟩ := List.mem_iff_getElem.mp present
  have hslot : outputs[slot]? = some target := by
    simpa [List.getElem?_eq_getElem hs] using congrArg some hval
  have unique (other : Nat) (hit : outputs[other]? = some target) : other = slot :=
    ((distinct.getElem?_inj hs).mp (hslot.trans hit.symm)).symm
  refine ⟨slot, hs, distinct.eraseIdx slot, ?_, ?_, unique⟩
  · intro h
    obtain ⟨other, away, hit⟩ := List.mem_eraseIdx_iff_getElem?.mp h
    exact away (unique other hit)
  · rw [← hval]
    exact reinsert_at hs

theorem insert_has_unique_target {α : Type} {target : α} {rest : List α} {slot : Nat}
    (available : slot ≤ rest.length) (fresh : target ∉ rest) :
    (rest.insertIdx slot target)[slot]? = some target ∧
      ∀ other : Nat, (rest.insertIdx slot target)[other]? = some target → other = slot := by
  constructor
  · simp [List.getElem?_insertIdx, available]
  · intro other hit
    by_cases same : other = slot
    · exact same
    · exfalso
      simp only [List.getElem?_insertIdx, same, ite_false] at hit
      split at hit
      · exact fresh (List.mem_iff_getElem?.mpr ⟨other, hit⟩)
      · exact fresh (List.mem_iff_getElem?.mpr ⟨other - 1, hit⟩)

theorem erase_recovers_rest {α : Type} (target : α) (rest : List α) (slot : Nat) :
    (rest.insertIdx slot target).eraseIdx slot = rest :=
  List.eraseIdx_insertIdx_self target

-- The counts share a sample space. The conditioner has mass slots / alphabet.
-- The bounded sampler retains at least half of the success mass under it.
theorem conditioned_count_bound {joint firstWins conditioned samples slots alphabet : Nat}
    {e d : Nat} (onlyIf : joint ≤ firstWins)
    (hardness : firstWins * d ≤ conditioned * (2 * e))
    (conditioner : conditioned * alphabet = samples * slots) :
    joint * d * alphabet ≤ samples * slots * (2 * e) := by
  calc
    joint * d * alphabet ≤ firstWins * d * alphabet := by
      exact Nat.mul_le_mul_right alphabet (Nat.mul_le_mul_right d onlyIf)
    _ ≤ (conditioned * (2 * e)) * alphabet := Nat.mul_le_mul_right alphabet hardness
    _ = (conditioned * alphabet) * (2 * e) := by ac_rfl
    _ = samples * slots * (2 * e) := by rw [conditioner]

end ConditionedPermutation
