import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.EquivFin

/- A correctness lemma for the segmented permutation check. The input facts
come from a finite computation, which is outside this Lean proof. -/
namespace FirstReturn

variable {α : Type*} (f : α → α) (B : α → Prop) (o : α)

/-- The next recorded segment has positive length. Its interior avoids the
boundary. Each intermediate endpoint is a boundary point different from
the origin, and the last endpoint is the origin. -/
def Trace (x : α) : List ℕ → Prop
  | [] => x = o
  | d :: ds => 0 < d ∧ (∀ j, 0 < j → j < d → ¬ B (f^[j] x)) ∧
      B (f^[d] x) ∧ (ds ≠ [] → f^[d] x ≠ o) ∧ Trace (f^[d] x) ds

theorem trace_closes (ho : B o) (x : α) (ds : List ℕ)
    (ht : Trace f B o x ds) :
    f^[ds.sum] x = o ∧ ∀ i, 0 < i → i < ds.sum → f^[i] x ≠ o := by
  induction ds generalizing x with
  | nil => simp [Trace] at ht; simp [ht]
  | cons d ds ih =>
    rw [Trace] at ht
    obtain ⟨_, hinside, _, hnext, htail⟩ := ht
    obtain ⟨hend, hfirst⟩ := ih _ htail
    rw [List.sum_cons, Nat.add_comm d ds.sum]
    constructor
    · rw [Function.iterate_add_apply]
      exact hend
    intro i hi hi'
    rcases lt_trichotomy i d with h | rfl | h
    · intro eq
      exact hinside _ hi h (eq.symm ▸ ho)
    · apply hnext
      intro hz
      simp [hz] at hi'
    · have hh := hfirst (i-d) (by omega) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h.le] at hh

/-- If the trace closes after every position, no injectivity assumption
or independently computed bitmap is needed. -/
theorem full_cycle [Fintype α] (ho : B o)
    (ds : List ℕ) (ht : Trace f B o o ds)
    (hs : ds.sum = Fintype.card α) :
    f^[Fintype.card α] o = o ∧
    Function.Bijective (fun i : Fin (Fintype.card α) => f^[i.val] o) := by
  obtain ⟨hc, hfirst⟩ := trace_closes f B o ho o ds ht
  rw [hs] at hc hfirst
  refine ⟨hc, (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩⟩
  have hneq (a b : Fin (Fintype.card α)) (hab : a < b) :
      f^[a.val] o ≠ f^[b.val] o := by
    intro he
    have hab' : a.val < b.val := hab
    apply hfirst (Fintype.card α - b.val + a.val) (by omega) (by omega)
    rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        Nat.sub_add_cancel b.isLt.le]
    exact hc
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hneq i j h heq)
  · exact h
  · exact False.elim (hneq j i h heq.symm)

/-- Every point lies on the orbit and has a predecessor. -/
theorem permutation [Fintype α] (ho : B o)
    (ds : List ℕ) (ht : Trace f B o o ds)
    (hs : ds.sum = Fintype.card α) :
    Function.Bijective f ∧ ∀ y, ∃ j < Fintype.card α, f^[j] o = y := by
  obtain ⟨hc, he⟩ := full_cycle f B o ho ds ht hs
  refine ⟨?_, fun y => ?_⟩
  · apply (Fintype.bijective_iff_surjective_and_card f).2
    refine ⟨?_,rfl⟩
    intro y
    obtain ⟨i, rfl⟩ := he.2 y
    change ∃ a, f a = f^[i.val] o
    cases h : i.val with
    | zero =>
      simp only [Function.iterate_zero_apply]
      refine ⟨f^[Fintype.card α - 1] o, ?_⟩
      rw [← Function.iterate_succ_apply' f (Fintype.card α - 1) o,
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      exact hc
    | succ j =>
      exact ⟨f^[j] o, (Function.iterate_succ_apply' f j o).symm⟩
  · obtain ⟨i, hi⟩ := he.2 y
    exact ⟨i.val, i.isLt, hi⟩

#print axioms trace_closes
#print axioms full_cycle
#print axioms permutation

end FirstReturn
