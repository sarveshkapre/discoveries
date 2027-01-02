import Sharing.Linear.Projection

/-! # Accounting for a block of independent packet variations
-/
namespace Middle
open Module Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {p : ℕ}

theorem layers (L : Submodule F V) (f : V →ₗ[F] U) (g : V →ₗ[F] W)
    (first : ∀ s, ∃ r ∈ L, f r = s)
    (second : ∀ t, ∃ r ∈ L, f r = 0 ∧ g r = t) :
    ∀ z, ∃ r ∈ L, (f.prod g) r = z := by
  rintro ⟨s,t⟩
  obtain ⟨r,hr,a⟩ := first s
  obtain ⟨u,hu,b,c⟩ := second (t-g r)
  refine ⟨r+u,L.add_mem hr hu,?_⟩
  change (f (r+u),g (r+u)) = (s,t)
  simp only [map_add,a,b,c,add_zero,add_sub_cancel]

variable [FiniteDimensional F V]

theorem restrict_image {L M : Submodule F V} (sub : L ≤ M) (f : V →ₗ[F] U)
    {k : ℕ} (small : rankOn L f + k ≤ rankOn M f) :
    dim L + k ≤ dim M := by
  have a := split_dim L f
  have b := split_dim M f
  have c : dim (L ⊓ LinearMap.ker f) ≤ dim (M ⊓ LinearMap.ker f) :=
    Submodule.finrank_mono (inf_le_inf_right _ sub)
  omega

theorem deduct {M : Submodule F V} (f : V →ₗ[F] Block F p)
    (full : ∀ y, ∃ r ∈ M, f r = y) :
    dim (M ⊓ LinearMap.ker f) + p = dim M := by
  have e := split_dim M f
  rwa [dim_onto _ _ full,block_dim,add_comm] at e

theorem pairs [FiniteDimensional F K] (P : U →ₗ[F] V) (Q : U →ₗ[F] K) :
    dim (LinearMap.range (P.prod Q)) ≤ dim (LinearMap.range P) + dim (LinearMap.range Q) := by
  let f := (LinearMap.range P).subtype.prodMap (LinearMap.range Q).subtype
  have e : LinearMap.range (P.prod Q) ≤ LinearMap.range f := by
    rintro _ ⟨r,rfl⟩
    exact ⟨(P.rangeRestrict r,Q.rangeRestrict r),rfl⟩
  exact (Submodule.finrank_mono e).trans (f.finrank_range_le.trans_eq finrank_prod)

end
end Middle
