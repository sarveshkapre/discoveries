import TypeClass
import PackedPrimal

/-! If every projected type class has at least m words, then a subset of the
joint type class of cardinality at least m / |Basis| has injective projections.
This follows by taking the largest fibre and cancelling its cardinality. -/
namespace CsirmazAudit

theorem typeclass_pack {A Basis : Type} [Fintype A] [Fintype Basis] [Nonempty Basis]
    {B : Basis → Type} [∀ b, Fintype (B b)] {n : ℕ}
    (seed : Fin n → A) (f : (b : Basis) → A → B b)
    (m : ℕ) (min_size : ∀ b, m ≤ Fintype.card (TypeClass (f b ∘ seed))) :
    ∃ C : Finset (TypeClass seed),
      (∀ b, Set.InjOn (TypeClass.project seed (f b)) ↑C) ∧ m ≤ C.card * Fintype.card Basis := by
  classical
  let v (b : Basis) : TypeClass (f b ∘ seed) := ⟨f b ∘ seed, Equiv.refl _, rfl⟩
  let size (b : Basis) := Fintype.card (TypeClass.Fibre (f b) (v b))
  obtain ⟨b, _, maxd⟩ := Finset.univ.exists_max_image size Finset.univ_nonempty
  let L := size b
  have fibres (j : Basis) (x : TypeClass seed) :
      Nat.card {y : TypeClass seed // TypeClass.project seed (f j) y =
        TypeClass.project seed (f j) x} ≤ L := by
    change Nat.card (TypeClass.Fibre (f j) (TypeClass.project seed (f j) x)) ≤ L
    rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (TypeClass.equivFibre (f j) (TypeClass.project seed (f j) x) (v j))]
    exact maxd j (Finset.mem_univ j)
  have hL : 0 < L := by
    obtain ⟨x, hx⟩ := TypeClass.project_surjective seed (f b) (v b)
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  obtain ⟨C, inj, bound⟩ := pack_dependent_views (fun j ↦ TypeClass.project seed (f j)) L fibres
  refine ⟨C, inj, Nat.le_of_mul_le_mul_right ?_ hL⟩
  calc
    m * L ≤ Fintype.card (TypeClass (f b ∘ seed)) * L := Nat.mul_le_mul_right L (min_size b)
    _ = Fintype.card (TypeClass seed) := (TypeClass.card_project_fibre (f b) (v b)).symm
    _ ≤ C.card * (Fintype.card Basis * L) := bound
    _ = _ := by rw [Nat.mul_assoc]

#print axioms typeclass_pack
end CsirmazAudit
