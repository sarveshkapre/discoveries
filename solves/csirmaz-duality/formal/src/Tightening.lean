import ConditionalEntropy

/-! Remove a coordinate's private information by adding a principal
extension of the corresponding rank, then conditioning on the new variable. -/
namespace CsirmazAudit
open Finset

theorem EntropyApproximable.tighten {P : Type} [Fintype P] [DecidableEq P]
    {h : Finset P → ℝ} (good : EntropyApproximable h) (p : P) (a : ℝ)
    (ha : 0 ≤ a) (zero : h ∅ = 0)
    (bound : ∀ S : Finset P, p ∉ S → h S + a ≤ h (insert p S)) :
    EntropyApproximable (fun S ↦ h S - if p ∈ S then a else 0) := by
  classical
  have ext := ((good.principal p a ha).conditional none).reindex (some : P → Option P)
  have old (S : Finset P) : oldPart (insert none (S.image some)) = S := by
    ext x
    simp [mem_oldPart]
  have normalization : principalProfile h p a {none} = a := by
    have e : oldPart ({none} : Finset (Option P)) = ∅ := by ext x; simp [mem_oldPart]
    have hsingle := bound ∅ (Finset.notMem_empty _)
    rw [principalProfile, if_pos (mem_singleton_self none), e, min_eq_right hsingle, zero, zero_add]
  have eq (S : Finset P) :
      principalProfile h p a (insert none (S.image some)) - principalProfile h p a {none} =
        h S - if p ∈ S then a else 0 := by
    rw [normalization, principalProfile, if_pos (mem_insert_self _ _), old]
    by_cases mem : p ∈ S
    · rw [if_pos mem, insert_eq_of_mem mem, min_eq_left (by linarith)]
    · rw [if_neg mem, min_eq_right (bound S mem)]
      ring
  simpa only [eq] using ext

#print axioms EntropyApproximable.tighten
end CsirmazAudit
