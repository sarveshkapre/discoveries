import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A type class is the orbit of a word under permutations of its coordinates.
Projecting a type class gives the full type class of the projected word,
and every fibre of the projection has the same size. -/
namespace CsirmazAudit

abbrev TypeClass {A : Type} {n : ℕ} (seed : Fin n → A) :=
  {word : Fin n → A // ∃ e : Equiv.Perm (Fin n), word = seed ∘ e}

namespace TypeClass

variable {A B : Type} {n : ℕ} (seed : Fin n → A)

noncomputable instance [Fintype A] : Fintype (TypeClass seed) :=
  Fintype.ofFinite _

def project (f : A → B) (word : TypeClass seed) : TypeClass (f ∘ seed) :=
  ⟨f ∘ word.val, by
    rcases word.property with ⟨e, he⟩
    exact ⟨e, congrArg (f ∘ ·) he⟩⟩

theorem project_surjective (f : A → B) : Function.Surjective (project seed f) := by
  intro y
  obtain ⟨e, eq⟩ := y.property
  exact ⟨⟨seed ∘ e, e, rfl⟩, Subtype.ext eq.symm⟩

def permute (e : Equiv.Perm (Fin n)) : Equiv.Perm (TypeClass seed) where
  toFun x := ⟨x.val ∘ e, by
    obtain ⟨s, hs⟩ := x.property
    exact ⟨e.trans s, congrArg (· ∘ e) hs⟩⟩
  invFun x := ⟨x.val ∘ e.symm, by
    obtain ⟨s, hs⟩ := x.property
    exact ⟨e.symm.trans s, congrArg (· ∘ e.symm) hs⟩⟩
  left_inv x := by apply Subtype.ext; funext i; change x.val (e (e.symm i)) = x.val i; simp
  right_inv x := by apply Subtype.ext; funext i; change x.val (e.symm (e i)) = x.val i; simp

variable {seed}

theorem project_permute (f : A → B) (e : Equiv.Perm (Fin n)) (x : TypeClass seed) :
    project seed f (permute seed e x) = permute (f ∘ seed) e (project seed f x) :=
  rfl

theorem transitive (x y : TypeClass seed) : ∃ e, permute seed e x = y := by
  obtain ⟨p, hp⟩ := x.property
  obtain ⟨q, hq⟩ := y.property
  refine ⟨q.trans p.symm, Subtype.ext (funext fun i ↦ ?_)⟩
  change x.val (p.symm (q i)) = y.val i
  rw [hp, hq]
  simp

abbrev Fibre (f : A → B) (v : TypeClass (f ∘ seed)) :=
  {x : TypeClass seed // project seed f x = v}

noncomputable instance [Fintype A] (f : A → B) (v : TypeClass (f ∘ seed)) :
    Fintype (Fibre f v) := Fintype.ofFinite _

/-- Word permutation transports any projection fibre bijectively to any other. -/
noncomputable def equivFibre (f : A → B) (v w : TypeClass (f ∘ seed)) :
    Fibre f v ≃ Fibre f w := by
  classical
  let e := (transitive v w).choose
  have he : permute (f ∘ seed) e v = w := (transitive v w).choose_spec
  let p := permute seed e
  let q := permute (f ∘ seed) e
  refine p.subtypeEquiv fun i ↦ ?_
  change (project seed f i = v) ↔ (project seed f (p i) = w)
  rw [project_permute, ← he]
  exact q.injective.eq_iff.symm

theorem card_project_fibre [Fintype A] [Fintype B] (f : A → B)
    (v : TypeClass (f ∘ seed)) :
    Fintype.card (TypeClass seed) =
      Fintype.card (TypeClass (f ∘ seed)) * Fintype.card (Fibre f v) := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (project seed f)), Fintype.card_sigma]
  simp only [show ∀ w : TypeClass (f ∘ seed),
      Fintype.card (Fibre f w) = Fintype.card (Fibre f v) from
    fun w ↦ Fintype.card_congr (equivFibre f w v), Finset.sum_const, Finset.card_univ]
  rfl

end TypeClass

#print axioms TypeClass.project_surjective
#print axioms TypeClass.card_project_fibre
end CsirmazAudit
