module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import PerfectAnonymous

@[expose] public section

namespace PerfectAnonymous

/-- Uniform-seed formulation: exactly one seed yields each ordered pair,
and a single share has the same number of seeds for every symbol. -/
theorem perfectUniformSharing :
    ∃ (share : Bool → Seed → Seat → Share) (decode : Share → Share → Share → Bool),
      (∀ s r i j k, i ≠ j → i ≠ k → j ≠ k →
        decode (share s r i) (share s r j) (share s r k) = s) ∧
      (∀ s i j, i ≠ j → ∀ x y, ∃! r, (share s r i, share s r j) = (x,y)) ∧
      (∀ s i x, Nonempty ({r : Seed // share s r i = x} ≃ Share)) := by
  refine ⟨deal, reconstruct, correct, ?_, ?_⟩
  · intro s i j ij x y
    have bij := pair_bijective s ij
    obtain ⟨r, hr⟩ := bij.2 (x,y)
    exact ⟨r, hr, fun u hu => bij.1 (hu.trans hr.symm)⟩
  · intro s i x
    obtain ⟨j, hji⟩ := exists_ne i
    let f := Equiv.ofBijective _ (pair_bijective s (Ne.symm hji))
    have to_fiber (y : Share) : deal s (f.symm (x,y)) i = x :=
      congrArg Prod.fst (f.apply_symm_apply (x,y))
    refine ⟨⟨fun r => deal s r.val j, fun y => ⟨f.symm (x,y),to_fiber y⟩, ?_, ?_⟩⟩
    · intro r
      apply Subtype.ext
      apply f.injective
      rw [f.apply_symm_apply]
      exact Prod.ext r.property.symm rfl
    · intro y
      exact congrArg Prod.snd (f.apply_symm_apply (x,y))

#print axioms perfectUniformSharing

end PerfectAnonymous
