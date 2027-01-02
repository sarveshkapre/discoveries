import Sharing.Copy.ConditionalDraw

/-! # A conditional copy as an entropy profile

For one coordinate c and any set T, adjoin R with the conditional law of
c given T. In the public interface J(U) means H(U,R). Using the old index
type for both profiles avoids a second indexing convention in applications.

See Zhang and Yeung (1998) for conditional copying in information inequalities.
-/

namespace CsirmazAudit.ObservationLaw
open Finset
noncomputable section

variable {P : Type} [DecidableEq P] (D : ObservationLaw P) (T : Finset P) (c : P)

/-- The properties used by the information inequality. The last two
express the copy law on subsets of T and conditional independence on supersets. -/
structure CopyProfile (J : Finset P → ℝ) : Prop where
  mono : Monotone J
  submod : ∀ U V, J (U ∪ V) + J (U ∩ V) ≤ J U + J V
  diminish : ∀ {U V}, U ⊆ V → J V - D.profile V ≤ J U - D.profile U
  same : ∀ {U}, U ⊆ T → J U = D.profile (insert c U)
  fresh : ∀ {U}, T ⊆ U → J U - D.profile U = D.profile (insert c T) - D.profile T

private abbrev kernel (t : (i : T) → D.Alphabet i.val) :=
  pushLaw (D.coordinate c) (D.law.condition (D.restrict T) t)

private def extension : ObservationLaw (Option P) where
  Row := D.Row × D.Alphabet c
  finiteRow := inferInstance
  law := D.law.withDraw (D.restrict T) (kernel D T c)
  Alphabet
    | none => D.Alphabet c
    | some i => D.Alphabet i
  finiteAlphabet
    | none => D.finiteAlphabet c
    | some i => D.finiteAlphabet i
  eqAlphabet
    | none => D.eqAlphabet c
    | some i => D.eqAlphabet i
  coordinate
    | none => Prod.snd
    | some i => D.coordinate i ∘ Prod.fst

private def joint (U : Finset P) := (extension D T c).profile (insert none (U.image some))

private theorem old (U : Finset P) :
    (extension D T c).profile (U.image some) = D.profile U := by
  rw [← profile_reindex]
  exact congrArg entropy (D.law.draw_old (D.restrict T) (kernel D T c) (D.restrict U))

private theorem pair (U : Finset P) :
    joint D T c U = entropy (margin (fun w ↦ (w.2, D.restrict U w.1))
      (D.law.withDraw (D.restrict T) (kernel D T c)).prob) := by
  let e : D.Alphabet c × ((i : U) → D.Alphabet i.val) ↪
      ((i : (insert none (U.image some) : Finset (Option P))) →
        (extension D T c).Alphabet i.val) := by
    let f : D.Alphabet c × ((i : U) → D.Alphabet i.val) →
        ((i : (insert none (U.image some) : Finset (Option P))) →
          (extension D T c).Alphabet i.val) :=
      fun z i ↦ match i with
      | ⟨none, _⟩ => z.1
      | ⟨some j, hj⟩ => z.2 ⟨j, by simpa using hj⟩
    refine ⟨f, ?_⟩
    intro x y eq
    refine Prod.ext (congrFun eq ⟨none, by simp⟩) ?_
    funext j
    exact congrFun eq ⟨some j.val, by simp⟩
  have same : (extension D T c).restrict (insert none (U.image some)) =
      e ∘ (fun w ↦ (w.2, D.restrict U w.1)) := by
    funext w i
    rcases i with ⟨_|j, _⟩ <;> rfl
  unfold joint profile
  rw [same, entropy_margin_embedding]
  rfl

private theorem copy_on {U : Finset P} (sub : U ⊆ T) :
    joint D T c U = D.profile (insert c U) := by
  let take := fun z : D.Alphabet c × ((i : T) → D.Alphabet i.val) ↦
    ((fun i : U ↦ z.2 ⟨i, sub i.property⟩), z.1)
  have eq := congrArg (margin take) (D.law.draw_copy (D.restrict T) (D.coordinate c))
  rw [margin_comp, margin_comp] at eq
  rw [pair, profile_insert]
  refine Eq.trans ?_ (congrArg entropy eq)
  exact (entropy_margin_embedding (fun w : D.Row × D.Alphabet c ↦ (w.2, D.restrict U w.1))
    (Equiv.prodComm _ _).toEmbedding (D.law.withDraw (D.restrict T) (kernel D T c)).prob).symm

private theorem independent {U : Finset P} (sub : T ⊆ U) :
    joint D T c U - D.profile U = D.profile (insert c T) - D.profile T := by
  let take := fun z : ((i : U) → D.Alphabet i.val) ↦
    fun i : T ↦ z ⟨i, sub i.property⟩
  rw [← copy_on D T c (Subset.refl T), pair, pair,
    D.law.draw_cost (D.restrict T) (kernel D T c) (D.restrict U) take (fun _ ↦ rfl),
    D.law.draw_cost (D.restrict T) (kernel D T c) (D.restrict T) id (fun _ ↦ rfl)]
  unfold profile
  abel

/-- Adjoin one conditional copy. No positivity assumption on single atoms. -/
theorem exists_copy : ∃ J, CopyProfile D T c J := by
  refine ⟨joint D T c, ?_, ?_, ?_, copy_on D T c, independent D T c⟩
  · intro U V sub
    exact (extension D T c).profile_mono (insert_subset_insert none (image_mono some sub))
  · intro U V
    have k := (extension D T c).profile_submod (insert none (U.image some))
      (insert none (V.image some))
    simpa only [joint, image_union, image_inter _ _ (Option.some_injective P),
      insert_union, union_insert, insert_idem, insert_inter_distrib] using k
  · intro U V sub
    have h : U.image some ⊆ V.image some := image_mono some sub
    have k := (extension D T c).profile_submod (insert none (U.image some)) (V.image some)
    rw [insert_union, union_eq_right.mpr h, insert_inter_of_notMem (by simp),
      inter_eq_left.mpr h, old D T c, old D T c] at k
    unfold joint
    linarith

end
end CsirmazAudit.ObservationLaw
