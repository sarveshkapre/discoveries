import Sharing.Linear.Dimension

/-! # The part of two decoders that must coincide
-/
namespace OnlineLinear
open Module
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]
  [AddCommGroup K] [Module F K]
variable [FiniteDimensional F W] [FiniteDimensional F K]

abbrev Block (F : Type) (p : ℕ) := Fin p → F

@[simp] theorem block_dim (p : ℕ) : finrank F (Block F p) = p := by
  simp [Block]

/-- A packet saving p symbols must carry p common decoder coordinates.
Use only the image of the packet, allowing redundant written coordinates. -/
theorem joint {p : ℕ} (X : V →ₗ[F] W) (a b : W →ₗ[F] K)
    (bound : dim (LinearMap.range X) + p ≤ 2 * finrank F K)
    (both : ∀ s, ∃ r, a (X r) = s ∧ b (X r) = s) :
    ∃ π : K →ₗ[F] Block F p, Function.Surjective π ∧
      ∀ r, π (a (X r)) = π (b (X r)) := by
  let D := LinearMap.range X
  let diff := a - b
  have enough : finrank F K ≤ dim (D ⊓ LinearMap.ker diff) := by
    have full : rankOn (D ⊓ LinearMap.ker diff) a = finrank F K := by
      apply dim_onto
      intro s
      obtain ⟨r,e,f⟩ := both s
      exact ⟨X r,⟨⟨r,rfl⟩,LinearMap.mem_ker.mpr (by simp [diff,e,f])⟩,e⟩
    rw [←full]
    exact Submodule.finrank_map_le _ _
  let P := D.map diff
  have room : finrank F (Block F p) ≤ finrank F (K ⧸ P) := by
    have h := split_dim D diff
    have q := P.finrank_quotient_add_finrank
    rw [block_dim]
    change dim D + p ≤ _ at bound
    change dim P + _ = _ at h
    unfold dim at *
    omega
  obtain ⟨f,hf⟩ := onto_of_le room
  refine ⟨f.comp P.mkQ, hf.comp P.mkQ_surjective, fun r ↦ ?_⟩
  have zero : P.mkQ (a (X r) - b (X r)) = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr ⟨X r,⟨r,rfl⟩,rfl⟩
  rw [map_sub,sub_eq_zero] at zero
  exact congrArg f zero

end
end OnlineLinear
