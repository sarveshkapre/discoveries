import HashRateAlgebra
import EntropySupport

/-! The two finite image upper bounds meet the collision lower bound up to a
constant independent of the word length and hash alphabet size. -/
namespace CsirmazAudit
open Real

theorem entropy_margin_le_log_factor {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq B] (f : T → A) (g : A → B) (law : FiniteLaw T) :
    entropy (margin (g ∘ f) law.prob) ≤ log (Fintype.card A) := by
  classical
  let : Fintype (Set.range (g ∘ f)) := Fintype.ofFinite _
  let : Fintype (Set.range g) := Fintype.ofFinite _
  have sub : Set.range (g ∘ f) ⊆ Set.range g := fun _ ⟨x, hx⟩ ↦ ⟨f x, hx⟩
  have count := (Fintype.card_le_of_injective _ (Set.inclusion_injective sub)).trans
    (Fintype.card_range_le g)
  have pos : 0 < Fintype.card (Set.range (g ∘ f)) := by
    have : Nonempty T := by
      by_contra! it
      let : IsEmpty T := it
      simpa using law.total
    exact Fintype.card_pos_iff.mpr ⟨⟨_, Set.mem_range_self (Classical.arbitrary T)⟩⟩
  exact (entropy_margin_le_log_range (g ∘ f) law).trans (log_le_log (by exact_mod_cast pos)
    (by exact_mod_cast count))

theorem hash_entropy_band
    {A B Q G : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Q] [Nonempty Q]
    [Fintype G] [DecidableEq G] [AddGroup G]
    {V : Q → Type} [∀ q, Fintype (V q)] [∀ q, DecidableEq (V q)]
    {n : ℕ} (word : Fin n → A) (coord : A → B) (view : (q : Q) → A → V q) :
    letI : Nonempty (TypeClass word) := ⟨⟨word, Equiv.refl _, rfl⟩⟩
    ∃ hash : TypeClass (coord ∘ word) → G, ∀ q,
      let joint := fun a ↦ (view q a, coord a);
      let midpoint := min (log (Fintype.card (TypeClass (joint ∘ word))))
        (log (Fintype.card (TypeClass (view q ∘ word))) + log (Fintype.card G))
      let h := entropy (margin (fun x : TypeClass word ↦
        (TypeClass.project word (view q) x, hash (TypeClass.project word coord x)))
          (uniformLaw (TypeClass word)).prob)
      midpoint - log (2 * Fintype.card Q) ≤ h ∧ h ≤ midpoint := by
  classical
  have : Nonempty (TypeClass word) := ⟨⟨word, Equiv.refl _, rfl⟩⟩
  obtain ⟨hash, lower⟩ := typeclass_hash_entropy (G := G) word coord view
  refine ⟨hash, fun q ↦ ?_⟩
  dsimp only
  let joint := fun a ↦ (view q a, coord a)
  have nonemptyJ : Nonempty (TypeClass (joint ∘ word)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  have nonemptyV : Nonempty (TypeClass (view q ∘ word)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  refine ⟨(collision_log_lower (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr nonemptyJ))
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr nonemptyV)) (by positivity) (by positivity)).trans
    (lower q), ?_⟩
  apply le_min
  · let g (x : TypeClass (joint ∘ word)) : TypeClass (view q ∘ word) × G :=
      (TypeClass.project (joint ∘ word) Prod.fst x,
        hash (TypeClass.project (joint ∘ word) Prod.snd x))
    exact entropy_margin_le_log_factor (TypeClass.project word joint) g (uniformLaw _)
  · have h := entropy_le_log_card (pushLaw
      (fun x : TypeClass word ↦ (TypeClass.project word (view q) x, hash (TypeClass.project word coord x)))
      (uniformLaw (TypeClass word)))
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h
    exact h

#print axioms hash_entropy_band
end CsirmazAudit
