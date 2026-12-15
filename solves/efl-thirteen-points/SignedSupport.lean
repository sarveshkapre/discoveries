import MatchedPairs
namespace PointExtension
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]
abbrev Blocks (α : Type) := Finset (Finset α)
variable {D A R : Blocks α} {S : Finset α}

def ok (D : Blocks α) (S : Finset α) (A : Blocks α) : Prop :=
  A ⊆ D ∧ (∀ e ∈ A, e.Nonempty ∧ e ⊆ S) ∧
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f

noncomputable def choices (D : Blocks α) (S : Finset α) :=
  D.powerset.filter (ok D S)

def cover (A : Blocks α) := A.biUnion id

omit [DecidableEq α] in
theorem in_choices : A ∈ choices D S ↔ ok D S A := by
  rw [choices,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

omit [DecidableEq α] in
theorem down {A R : Blocks α} (ha : A ∈ choices D S) (hr : R ⊆ A) :
    R ∈ choices D S := by
  obtain ⟨h₁,h₂,h₃⟩ := in_choices.mp ha
  exact in_choices.mpr ⟨hr.trans h₁,fun e he => h₂ e (hr he),
    fun e he f hf => h₃ e (hr he) f (hr hf)⟩

theorem contains_point {x : α} : x ∈ cover R ↔ ∃ e ∈ R, x ∈ e := mem_biUnion

theorem restrict_lines (ha : A ∈ choices D S) (hr : R ⊆ A) :
    A \ R ∈ choices D (S \ cover R) := by
  obtain ⟨h₁,h₂,h₃⟩ := in_choices.mp (down ha (sdiff_subset (t:=R)))
  refine in_choices.mpr ⟨h₁,?_,h₃⟩
  intro e he
  refine ⟨(h₂ e he).1,?_⟩
  intro x hx
  refine mem_sdiff.mpr ⟨(h₂ e he).2 hx,?_⟩
  intro hc
  obtain ⟨f,hf,hx'⟩ := contains_point.mp hc
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have hne : e ≠ f := fun hef => hn (hef.symm ▸ hf)
  exact disjoint_left.mp ((in_choices.mp ha).2.2 e he f (hr hf) hne) hx hx'

theorem cross (_hr : R ∈ choices D S) (ha : A ∈ choices D (S \ cover R))
    {e f : Finset α} (he : e ∈ R) (hf : f ∈ A) : Disjoint e f := by
  apply disjoint_left.mpr
  intro x hx hy
  have h := ((in_choices.mp ha).2.1 f hf).2 hy
  exact (mem_sdiff.mp h).2 (contains_point.mpr ⟨e,he,hx⟩)

theorem join_lines (hr : R ∈ choices D S) (ha : A ∈ choices D (S \ cover R)) :
    R ∪ A ∈ choices D S := by
  obtain ⟨r₁,r₂,r₃⟩ := in_choices.mp hr
  obtain ⟨a₁,a₂,a₃⟩ := in_choices.mp ha
  refine in_choices.mpr ⟨union_subset r₁ a₁,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact r₂ e h
    · exact ⟨(a₂ e h).1,(a₂ e h).2.trans sdiff_subset⟩
  · intro e he f hf hne
    rcases mem_union.mp he with h|h <;> rcases mem_union.mp hf with g|g
    · exact r₃ _ h _ g hne
    · exact cross hr ha h g
    · exact (cross hr ha g h).symm
    · exact a₃ _ h _ g hne

theorem extensions (hr : R ∈ choices D S) :
    ((choices D S).filter fun A => R ⊆ A).card = (choices D (S \ cover R)).card := by
  refine card_bij' (fun a _ => a \ R) (fun b _ => R ∪ b) ?_ ?_ ?_ ?_
  · intro a ha
    exact restrict_lines (mem_filter.mp ha).1 (mem_filter.mp ha).2
  · intro b hb
    exact mem_filter.mpr ⟨join_lines hr hb,subset_union_left⟩
  · intro a ha
    exact union_sdiff_of_subset (mem_filter.mp ha).2
  · intro b hb
    ext e
    rw [mem_sdiff,mem_union]
    constructor
    · exact fun h => h.1.resolve_left h.2
    · intro he
      refine ⟨Or.inr he,?_⟩
      intro her
      obtain ⟨x,hx⟩ := ((in_choices.mp hr).2.1 e her).1
      exact disjoint_left.mp (cross hr hb her he) hx hx

noncomputable def signedPerfect (D : Blocks α) (S T : Finset α) : ℤ :=
  ∑ R ∈ (choices D S).filter (fun R => cover R = T), (-1:ℤ)^R.card

theorem matching_pairs (D : Blocks α) (S : Finset α) :
    ((pairs (choices D S)).card : ℤ) =
      ∑ T ∈ S.powerset, signedPerfect D S T * ((choices D (S \ T)).card:ℤ)^2 := by
  have hsub : ∀ R ∈ choices D S, cover R ∈ S.powerset := by
    intro R hr
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨e,he,h⟩ := contains_point.mp hx
    exact ((in_choices.mp hr).2.1 _ he).2 h
  rw [signed_pairs _ (fun _ ha _ hs => down ha hs),← sum_fiberwise_of_maps_to hsub]
  apply sum_congr rfl
  intro T _
  rw [signedPerfect,sum_mul]
  apply sum_congr rfl
  intro R hr
  obtain ⟨hm,he⟩ := mem_filter.mp hr
  rw [extensions hm,he]

end PointExtension
#print axioms PointExtension.extensions
#print axioms PointExtension.matching_pairs
