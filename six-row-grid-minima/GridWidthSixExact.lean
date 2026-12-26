module

public import GridWidthSix
public import GridWidthSixTiles

@[expose] public section

namespace GridWidthSix

def stateBits (state : State) : ℕ × ℕ := fastStates state.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem all_transitions_checked : ∀ s : State, ∀ present : Column,
    (step s present).map stateBits = concreteStep present (stateBits s) := by
  decide +kernel

def gridWalk (initial : Option (ℕ × ℕ)) (word : List Column) : Option (ℕ × ℕ) :=
  word.foldl (fun state mask => state.bind (geometryStep mask)) initial

set_option maxRecDepth 4096 in
theorem compareWalk (word : List Column) (initial : Option State) :
    (walk initial word).map stateBits = gridWalk (initial.map stateBits) word := by
  induction word generalizing initial with
  | nil => rfl
  | cons present rest ih =>
    change (walk (initial.bind (fun state => step state present)) rest).map stateBits =
      gridWalk ((initial.map stateBits).bind (geometryStep present)) rest
    rw [ih]
    have hInitial :
        (initial.bind (fun state => step state present)).map stateBits =
          (initial.map stateBits).bind (geometryStep present) := by
      cases initial with
      | none => rfl
      | some state =>
        change (step state present).map stateBits = geometryStep present (stateBits state)
        rw [← concrete_eq_geometry]
        exact all_transitions_checked state present
    exact congrArg (fun state => gridWalk state rest) hInitial

/-- The geometric interpretation independently enumerates possible vertical
edges in each column and checks the component structure at its boundary.
The second bit in the multiplicity-one mask represents a completed cycle. -/
def uniquelyHamiltonian (word : List Column) : Prop :=
  ∃ counts, gridWalk (some (1, 0)) word = some counts ∧ counts.1.testBit 1 = true

private theorem optionTransport {α β : Type} (a : Option α) (f : α → β) (P : β → Prop) :
    (∃ x, a = some x ∧ P (f x)) ↔ (∃ y, a.map f = some y ∧ P y) := by
  cases a <;> simp

set_option maxRecDepth 4096 in
theorem accepted_iff_uniquelyHamiltonian (word : List Column) :
    accepted word ↔ uniquelyHamiltonian word := by
  have h := compareWalk word (some 0)
  have hStart : stateBits 0 = (1, 0) := by decide +kernel
  change (walk (some 0) word).map stateBits = gridWalk (some (stateBits 0)) word at h
  rw [hStart] at h
  have ht := optionTransport (walk (some 0) word) stateBits (fun v => v.1.testBit 1 = true)
  rw [h] at ht
  exact ht

set_option maxRecDepth 4096 in
theorem exact_grid_minimum (n : ℕ) (hn : 16 ≤ n) :
    (∀ word : List Column, word.length = n → uniquelyHamiltonian word →
      2 * (n / 5) + 2 ≤ cost word) ∧
    (∃ word : List Column, word.length = n ∧ cost word = 2 * (n / 5) + 2 ∧
      uniquelyHamiltonian word) := by
  have ⟨hl, hu⟩ := width_six_eventual_minimum n hn
  refine ⟨fun word hlen hU => hl word hlen ((accepted_iff_uniquelyHamiltonian word).mpr hU), ?_⟩
  obtain ⟨word, hlen, hcost, hA⟩ := hu
  exact ⟨word, hlen, hcost, (accepted_iff_uniquelyHamiltonian word).mp hA⟩

#print axioms exact_grid_minimum

end GridWidthSix
