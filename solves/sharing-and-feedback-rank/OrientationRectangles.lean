import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace OrientationRectangles

/-- Raw coordinates are the two arm bits at each paid gate. -/
structure Diagram (I : Type*) where
  outputs : Set I
  reads : I → Bool → I → Prop

variable {I : Type*}

def arm (D : Diagram I) (raw : Set (I × Bool)) (state : Set I) (i : I) (b : Bool) :=
  (i,b) ∈ raw ∨ ∃ j ∈ state, D.reads i b j

def advance (D : Diagram I) (raw : Set (I × Bool)) : Set I →o Set I where
  toFun state := {i | ∀ b, arm D raw state i b}
  monotone' := by
    intro s t sub i hi b
    rcases hi b with hr | ⟨j,hj,hread⟩
    · exact Or.inl hr
    · exact Or.inr ⟨j,sub hj,hread⟩

def accepts (D : Diagram I) (raw : Set (I × Bool)) :=
  ∃ i ∈ D.outputs, i ∈ (advance D raw).lfp

/-- Gates reachable by tracing only the selected arm, starting at all outputs. -/
inductive Reached (D : Diagram I) (o : I → Bool) : I → Prop
  | output {i} : i ∈ D.outputs → Reached D o i
  | reader {i j} : Reached D o i → D.reads i (o i) j → Reached D o j

def mask (D : Diagram I) (o : I → Bool) : Set (I × Bool) :=
  {p | Reached D o p.1 ∧ o p.1 = p.2}

theorem false_iff_cut (D : Diagram I) (raw : Set (I × Bool)) :
    ¬ accepts D raw ↔ ∃ o, Disjoint (mask D o) raw := by
  classical
  let s := (advance D raw).lfp
  have fixed : advance D raw s = s := (advance D raw).map_lfp
  constructor
  · intro no
    have armChoice (i : I) : ∃ b, i ∉ s → ¬ arm D raw s i b := by
      by_cases h : i ∈ s
      · exact ⟨false,fun hn => (hn h).elim⟩
      · have nf : ¬ ∀ b, arm D raw s i b := by
          intro ha
          apply h
          rw [← fixed]
          exact ha
        obtain ⟨b,hb⟩ := not_forall.mp nf
        exact ⟨b,fun _ => hb⟩
    choose o ho using armChoice
    have absent {i} (h : Reached D o i) : i ∉ s := by
      induction h with
      | output h => exact fun hi => no ⟨_,h,hi⟩
      | reader _ hr ih => exact fun hj => ho _ ih (Or.inr ⟨_,hj,hr⟩)
    refine ⟨o,Set.disjoint_left.mpr ?_⟩
    rintro ⟨i,b⟩ ⟨h,eq⟩ hb
    exact ho i (absent h) (Or.inl (eq.symm ▸ hb))
  · rintro ⟨o,dis⟩ ⟨i,hout,hi⟩
    let keep : Set I := {j | ¬ Reached D o j}
    have closed : advance D raw keep ⊆ keep := by
      intro j hfire hj
      rcases hfire (o j) with hraw | ⟨u,hu,reads⟩
      · exact Set.disjoint_left.mp dis ⟨hj,rfl⟩ hraw
      · exact hu (Reached.reader hj reads)
    exact (advance D raw).lfp_le closed hi (Reached.output hout)

theorem reached_congr (D : Diagram I) {o p : I → Bool}
    (h : ∀ i, Reached D o i → o i = p i) {j} :
    Reached D o j ↔ Reached D p j := by
  have back {i} (r : Reached D p i) : Reached D o i := by
    induction r with
    | output hi => exact Reached.output hi
    | reader _ hr ih => exact Reached.reader ih (by simpa [h _ ih] using hr)
  constructor
  · intro r
    induction r with
    | output hi => exact Reached.output hi
    | reader hp hr ih => exact Reached.reader ih (by rwa [← h _ hp])
  · exact back

theorem mask_congr (D : Diagram I) {o p : I → Bool}
    (h : ∀ i, Reached D o i → o i = p i) : mask D o = mask D p := by
  ext ⟨i,b⟩
  change (Reached D o i ∧ o i = b) ↔ (Reached D p i ∧ p i = b)
  rw [← reached_congr D h]
  exact and_congr_right (fun hi => by rw [h _ hi])

theorem masks_incomparable (D : Diagram I) {o p : I → Bool}
    (sub : mask D o ⊆ mask D p) : mask D o = mask D p :=
  mask_congr D (fun i hi => (sub (show (i,o i) ∈ mask D o from ⟨hi,rfl⟩)).2.symm)

/-- A rectangle cover indexed by J. -/
def ZeroCover {X Y : Type*} (G : X → Y → Prop) (J : Type*) :=
  ∃ r : J → Set X, ∃ c : J → Set Y, ∀ x y, ¬ G x y ↔ ∃ j, x ∈ r j ∧ y ∈ c j

def universal (D : Diagram I) (x y : Set (I × Bool)) := accepts D (x ∪ y)

abbrev Masks (D : Diagram I) := Set.range (mask D)

theorem negative_cover (D : Diagram I) : ZeroCover (universal D) (Masks D) := by
  classical
  let shore (m : Masks D) := {w : Set (I × Bool) | Disjoint (m : Set _) w}
  refine ⟨shore,shore,?_⟩
  intro x y
  rw [universal,false_iff_cut]
  constructor
  · rintro ⟨o,h⟩
    exact ⟨⟨mask D o,o,rfl⟩,h.mono_right Set.subset_union_left,h.mono_right Set.subset_union_right⟩
  · rintro ⟨⟨m,o,rfl⟩,hx,hy⟩
    exact ⟨o,disjoint_sup_right.mpr ⟨hx,hy⟩⟩

/-- Maximal false diagonal entries require different rectangles. -/
theorem cover_injection (D : Diagram I) {J : Type*} (h : ZeroCover (universal D) J) :
    Nonempty (Masks D ↪ J) := by
  classical
  obtain ⟨r,c,covers⟩ := h
  have diag (m : Masks D) : ∃ j, (m.val)ᶜ ∈ r j ∧ (m.val)ᶜ ∈ c j := by
    obtain ⟨o,ho⟩ := m.property
    apply (covers _ _).mp
    rw [universal,false_iff_cut]
    exact ⟨o,by rw [ho,Set.union_self]; exact disjoint_compl_right⟩
  choose label hl hr using diag
  refine ⟨⟨label,?_⟩⟩
  intro m n heq
  have neg := (covers _ _).2 ⟨label m,hl m,heq ▸ hr n⟩
  obtain ⟨p,hp⟩ := (false_iff_cut D _).1 neg
  have sub {u : Set (I × Bool)} (dis : Disjoint (mask D p) uᶜ) : mask D p ⊆ u := by
    intro z hz
    by_contra hnu
    exact Set.disjoint_left.mp dis hz hnu
  obtain ⟨o,ho⟩ := m.property
  obtain ⟨q,hq⟩ := n.property
  have hm := sub (hp.mono_right Set.subset_union_left)
  have hn := sub (hp.mono_right Set.subset_union_right)
  rw [← ho] at hm
  rw [← hq] at hn
  apply Subtype.ext
  exact ho.symm.trans ((masks_incomparable D hm).symm.trans ((masks_incomparable D hn).trans hq))

theorem injective_masks_reach_all (D : Diagram I) (h : Function.Injective (mask D))
    (o : I → Bool) (i : I) : Reached D o i := by
  classical
  by_contra missing
  let p := Function.update o i (!(o i))
  have same (j : I) (hj : Reached D o j) : o j = p j := by
    have hji : j ≠ i := fun eq => missing (eq ▸ hj)
    simp [p,hji]
  have bad := congrFun (h (mask_congr D same)) i
  simp [p] at bad

theorem flat_of_injective_masks (D : Diagram I) (h : Function.Injective (mask D))
    (raw : Set (I × Bool)) : accepts D raw ↔ ∃ i, ∀ b, (i,b) ∈ raw := by
  classical
  constructor
  · intro acceptsRaw
    by_contra! none
    choose o ho using none
    apply (false_iff_cut D raw).2 ⟨o,?_⟩ acceptsRaw
    apply Set.disjoint_left.mpr
    rintro ⟨i,b⟩ ⟨_,eq⟩ hy
    exact ho i (eq.symm ▸ hy)
  · rintro ⟨i,rawi⟩
    by_contra no
    obtain ⟨o,dis⟩ := (false_iff_cut D raw).1 no
    exact Set.disjoint_left.mp dis ⟨injective_masks_reach_all D h o i,rfl⟩ (rawi (o i))

theorem restriction_cover (D : Diagram I) {X Y : Type*}
    (rows : X → Set (I × Bool)) (cols : Y → Set (I × Bool)) :
    ZeroCover (fun x y => universal D (rows x) (cols y)) (Masks D) := by
  obtain ⟨R,C,h⟩ := negative_cover D
  exact ⟨fun j => rows ⁻¹' R j,fun j => cols ⁻¹' C j,fun x y => h _ _⟩

/-- On a restriction, reaching the theoretical rectangle maximum forces an
equivalent parallel circuit on the very same raw inputs. -/
theorem flat_of_rank {k : Nat} (D : Diagram (Fin k)) {X Y : Type*}
    (rows : X → Set (Fin k × Bool)) (cols : Y → Set (Fin k × Bool))
    (lower : ∀ n, ZeroCover (fun x y => universal D (rows x) (cols y)) (Fin n) →
      2^k ≤ n) (x : X) (y : Y) :
    universal D (rows x) (cols y) ↔ ∃ i, ∀ b, (i,b) ∈ rows x ∪ cols y := by
  classical
  let _ := Fintype.ofFinite (Masks D)
  let eqv := Fintype.equivFin (Masks D)
  obtain ⟨L,R,H⟩ := restriction_cover D rows cols
  have low := lower (Fintype.card (Masks D))
    ⟨fun j => L (eqv.symm j),fun j => R (eqv.symm j),by
      intro u v
      rw [H]
      exact ⟨fun ⟨m,hm⟩ => ⟨eqv m,by simpa using hm⟩,fun ⟨n,hn⟩ => ⟨eqv.symm n,hn⟩⟩⟩
  let proj := Set.rangeFactorization (mask D)
  have onto : Function.Surjective proj := Set.rangeFactorization_surjective
  have upper : Fintype.card (Masks D) ≤ Fintype.card (Fin k → Bool) :=
    Fintype.card_le_of_surjective proj onto
  have choices : Fintype.card (Fin k → Bool) = 2^k := by simp
  have eq : Fintype.card (Fin k → Bool) = Fintype.card (Masks D) := by omega
  have inj := ((Fintype.bijective_iff_surjective_and_card proj).2 ⟨onto,eq⟩).1
  apply flat_of_injective_masks
  exact fun o p hop => inj (Subtype.ext hop)

#print axioms flat_of_rank
#print axioms false_iff_cut
#print axioms negative_cover
#print axioms cover_injection
#print axioms flat_of_injective_masks
end OrientationRectangles
