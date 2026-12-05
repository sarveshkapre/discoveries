import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

namespace EqualityFibres

variable {ι β α : Type*}

def ConstantOn (partition : ι → β) (labels : ι → α) : Prop :=
  ∀ i j, partition i = partition j → labels i = labels j

/-- A label assignment obeying the required equalities is a function on
the components. Different components may receive the same label. -/
noncomputable def assignmentsEquiv (partition : ι → β)
    (complete : Function.Surjective partition) :
    (β → α) ≃ {labels : ι → α // ConstantOn partition labels} where
  toFun labels := ⟨labels ∘ partition, fun i j h => congrArg labels h⟩
  invFun labels b := labels.val (Classical.choose (complete b))
  left_inv labels := by
    funext b
    exact congrArg labels (Classical.choose_spec (complete b))
  right_inv labels := by
    apply Subtype.ext
    funext i
    exact labels.property _ _ (Classical.choose_spec (complete (partition i)))

/-- A forest with `e` independent equality edges on `v` active vertices
has `v - e` components, giving the count used in the tail bound. -/
theorem assignmentCount {v e q : ℕ} (partition : Fin v → Fin (v-e))
    (complete : Function.Surjective partition) :
    letI := Fintype.ofEquiv (Fin (v-e) → Fin q) (assignmentsEquiv partition complete)
    Fintype.card {labels : Fin v → Fin q // ConstantOn partition labels} = q^(v-e) := by
  classical
  let _ := Fintype.ofEquiv (Fin (v-e) → Fin q) (assignmentsEquiv partition complete)
  rw [← Fintype.card_congr (assignmentsEquiv partition complete)]
  simp

end EqualityFibres
