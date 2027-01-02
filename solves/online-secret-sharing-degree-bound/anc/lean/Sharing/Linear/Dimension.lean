import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Image dimensions on a prescribed space of variations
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

abbrev dim (L : Submodule F V) := finrank F L

abbrev rankOn (L : Submodule F V) (f : V →ₗ[F] U) := dim (L.map f)

/-- Rank-nullity with all subspaces in their original ambient space. -/
theorem split_dim [FiniteDimensional F V] (L : Submodule F V) (f : V →ₗ[F] U) :
    rankOn L f + dim (L ⊓ LinearMap.ker f) = dim L := by
  have ker : (LinearMap.ker (f.domRestrict L)).map L.subtype = L ⊓ LinearMap.ker f := by
    ext x
    exact ⟨fun ⟨y,h,e⟩ ↦ e ▸ (show y.val ∈ L ⊓ LinearMap.ker f from ⟨y.property,h⟩),
      fun h ↦ ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  have r := (f.domRestrict L).finrank_range_add_finrank_ker
  unfold dim rankOn
  rw [←ker,Submodule.finrank_map_subtype_eq,←LinearMap.range_domRestrict]
  exact r

theorem dim_onto (L : Submodule F V) (f : V →ₗ[F] U)
    (h : ∀ y : U, ∃ x ∈ L, f x = y) : rankOn L f = finrank F U := by
  have e : L.map f = ⊤ := eq_top_iff.mpr fun y _ ↦ h y
  unfold rankOn dim
  rw [e,finrank_top]

theorem onto_of_le [FiniteDimensional F V] [FiniteDimensional F U] (h : finrank F U ≤ finrank F V) :
    ∃ f : V →ₗ[F] U, Function.Surjective f := by
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨f,e⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨f,fun u ↦ ⟨g u,DFunLike.congr_fun e u⟩⟩

variable [FiniteDimensional F V]

/-- Measuring two linear functions in succession. -/
theorem paired (L : Submodule F V) (f : V →ₗ[F] U) (g : V →ₗ[F] W) :
    rankOn L (f.prod g) = rankOn L f + rankOn (L ⊓ LinearMap.ker f) g := by
  have a := split_dim L (f.prod g)
  have b := split_dim L f
  have c := split_dim (L ⊓ LinearMap.ker f) g
  rw [LinearMap.ker_prod,←inf_assoc] at a
  omega

theorem block_cost (L N : Submodule F V) (f : V →ₗ[F] U) (g : V →ₗ[F] W)
    (zero : N ≤ LinearMap.ker f) :
    rankOn L f + rankOn (L ⊓ N) g ≤ rankOn L g + rankOn (L ⊓ LinearMap.ker g) f := by
  have hm : rankOn (L ⊓ N) g ≤ rankOn (L ⊓ LinearMap.ker f) g :=
    Submodule.finrank_mono (Submodule.map_mono (inf_le_inf_left _ zero))
  have e : rankOn L (f.prod g) = rankOn L (g.prod f) := by
    have a := split_dim L (f.prod g)
    have b := split_dim L (g.prod f)
    rw [LinearMap.ker_prod,inf_comm (LinearMap.ker f)] at a
    rw [LinearMap.ker_prod] at b
    omega
  rw [paired,paired] at e
  omega

end
end OnlineLinear
