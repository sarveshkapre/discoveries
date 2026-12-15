import LinkInvariant
import CliqueForm

namespace Thirteen
def Representatives (R : Finset ListOfBlocks) := (R : Set ListOfBlocks).PairwiseDisjoint copies

noncomputable def weighted (R : Finset ListOfBlocks) (s : Flag → ListOfBlocks) (t : ℕ) :=
  ∑ a ∈ R, (Nat.factorial 13 / (permutations a a).card) * (linksAt s t a).card

attribute [local irreducible] flags linksAt retained copies permutations

theorem weighted_count {R : Finset ListOfBlocks} (rep : Representatives R)
    {s : Flag → ListOfBlocks} (hs : IsSide s) (t : ℕ) :
    (retained t (included R) s).card = weighted R s t := by
  let U := R.biUnion copies
  have maps : Set.MapsTo s ↑(retained t (included R) s) ↑U :=
    fun e h => (closure_iff R (s e)).mp ((in_retained (side:=s) (t:=t) (K:=included R) (e:=e)).mp h).2
  have eq (a : ListOfBlocks) (ha : a ∈ U) :
      ((retained t (included R) s).filter fun e => s e = a) = linksAt s t a := by
    ext e
    rw [Finset.mem_filter,in_retained,in_links]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,rfl⟩
      exact ⟨⟨h,(closure_iff R _).mpr ha⟩,rfl⟩
  calc
    _ = ∑ a ∈ U, ((retained t (included R) s).filter fun e => s e = a).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ = ∑ a ∈ U, (linksAt s t a).card := Finset.sum_congr rfl fun a ha =>
      congrArg Finset.card (eq a ha)
    _ = ∑ b ∈ R, ∑ a ∈ copies b, (linksAt s t a).card := Finset.sum_biUnion rep
    _ = _ := by
      unfold weighted
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← class_size]
      exact Finset.sum_const_nat fun _ h => same_count hs t h

def Matches (R : Finset ListOfBlocks) :=
  ∀ t < 26, weighted R Prod.fst t = weighted R Prod.snd t

theorem balanced_of_matches {R : Finset ListOfBlocks} (rep : Representatives R)
    (h : Matches R) : Balance (included R) := by
  intro t lt
  rw [weighted_count rep (s:=Prod.fst) (fun _ _ => rfl),
    weighted_count rep (s:=Prod.snd) (fun _ _ => rfl)]
  exact h t lt

theorem weighted_color {R : Finset ListOfBlocks} (rep : Representatives R) (base : ∅ ∈ R)
    (h : Matches R) (col : colored R) :
    ∀ H, Linear H → Colorable H :=
  from_census (R := (R : Set ListOfBlocks)) base (balanced_of_matches rep h) col

theorem weighted_cliques {R : Finset ListOfBlocks} (rep : Representatives R) (base : ∅ ∈ R)
    (h : Matches R) (col : colored R) {α : Type} [DecidableEq α]
    (C : Point → Finset α) (sep : Separate C) (size : ∀ i, (C i).card=13) :
    ∃ f : α → Point, ∀ i, Set.InjOn f (C i) :=
  cliques sep size (weighted_color rep base h col)

end Thirteen
#print axioms Thirteen.weighted_count
#print axioms Thirteen.weighted_color
#print axioms Thirteen.weighted_cliques
