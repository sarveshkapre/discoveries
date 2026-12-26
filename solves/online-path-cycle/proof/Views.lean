import Keys

/-!
# Transporting entire group observations

After removing the last vertex, the authorized subsets are exactly those of the path.
The equivalence `view` reindexes the entire dependent tuple of shares. This preserves
the decoder and the joint law, even when participant alphabets differ.
-/

namespace Unified
open CsirmazAudit Finset

theorem induced (S : Finset Six.V) : Six.auth S ↔ Seven.auth (S.image keep) := by
  have mem (i : Six.V) : keep i ∈ S.image keep ↔ i ∈ S := by
    simp [mem_image, keep, (Fin.castSucc_injective 6).eq_iff]
  have last : (6 : Seven.V) ∉ S.image keep := by
    intro h
    obtain ⟨i, _, e⟩ := mem_image.mp h
    fin_cases i <;> contradiction
  have m0 : (0 : Seven.V) ∈ S.image keep ↔ 0 ∈ S := mem 0
  have m1 : (1 : Seven.V) ∈ S.image keep ↔ 1 ∈ S := mem 1
  have m2 : (2 : Seven.V) ∈ S.image keep ↔ 2 ∈ S := mem 2
  have m3 : (3 : Seven.V) ∈ S.image keep ↔ 3 ∈ S := mem 3
  have m4 : (4 : Seven.V) ∈ S.image keep ↔ 4 ∈ S := mem 4
  have m5 : (5 : Seven.V) ∈ S.image keep ↔ 5 ∈ S := mem 5
  simp only [Six.auth, Seven.auth, m0, m1, m2, m3, m4, m5, last, and_false, false_and, or_false]

/-- Precompose the share index while keeping the outcome space, law and secret unchanged. -/
def pull {P Q : Type} (D : FiniteScheme Q) (f : P → Q) : FiniteScheme P where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet i := D.Alphabet (f i)
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share i := D.share (f i)

noncomputable def liftSet (S : Finset Six.V) : S ≃ (S.image keep) :=
  Equiv.ofBijective (fun i => ⟨keep i.val, mem_image_of_mem keep i.property⟩) (by
    constructor
    · intro i j e
      exact Subtype.ext (Fin.castSucc_injective 6 (congrArg Subtype.val e))
    · intro j
      obtain ⟨i, hi, h⟩ := mem_image.mp j.property
      exact ⟨⟨i, hi⟩, Subtype.ext h⟩)

noncomputable def view (D : FiniteScheme Seven.V) (S : Finset Six.V) :
    (∀ i : S.image keep, D.Alphabet i.val) ≃ (∀ i : S, (pull D keep).Alphabet i.val) :=
  Equiv.piCongrLeft' (fun i : S.image keep => D.Alphabet i.val) (liftSet S).symm

-- Extend an equivalence of view events to the joint event with the same secret.
private theorem pair_event {A B C : Type} {a a' : A} {b b' : B} {c c' : C}
    (h : b = b' ↔ c = c') : (a, b) = (a', b') ↔ (a, c) = (a', c') := by
  simp only [Prod.mk.injEq, h]

/-- Restriction to the first six positions preserves perfect sharing. -/
theorem restrictPerfect (D : FiniteScheme Seven.V) (h : D.perfect Seven.auth) :
    (pull D keep).perfect Six.auth := by
  obtain ⟨hSize, hDecode, hPrivate⟩ := h
  refine ⟨hSize, ?_, ?_⟩
  · intro S ok
    obtain ⟨decode, hd⟩ := hDecode (S.image keep) ((induced S).mp ok)
    refine ⟨decode ∘ (view D S).symm, fun x hx => ?_⟩
    change decode ((view D S).symm (view D S (D.observe (S.image keep) x))) = D.secret x
    rw [Equiv.symm_apply_apply]
    exact hd x hx
  · intro S no s v
    -- Each tuple equality describes the very same event before and after reindexing.
    have event (x : D.Outcome) : (pull D keep).observe S x = v ↔
        D.observe (S.image keep) x = (view D S).symm v :=
      ((view D S).eq_symm_apply (x := v) (y := D.observe (S.image keep) x)).symm
    have priv := hPrivate (S.image keep) (mt (induced S).mpr no) s ((view D S).symm v)
    refine Eq.trans ?_ (Eq.trans priv ?_)
    · unfold margin
      refine Finset.sum_congr rfl fun x _ => ?_
      apply if_congr _ rfl rfl
      exact pair_event (event x)
    · apply congrArg (fun z : ℝ => margin D.secret D.law.prob s * z)
      unfold margin
      refine Finset.sum_congr rfl fun x _ => ?_
      exact if_congr (event x).symm rfl rfl

end Unified
