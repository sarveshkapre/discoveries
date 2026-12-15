import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Image

/-!
Local inequalities for the saturation search. Edges are oriented once
for counting purposes. New edges are oriented away from the fresh vertex.
-/
namespace CutExtension
open Finset
variable {A : Type} [DecidableEq A]

def lost (E : Finset (A × A)) (f : A → Bool) :=
  (E.filter fun e => f e.1 = f e.2).card

omit [DecidableEq A] in
theorem monotone {D E : Finset (A × A)} (h : D ⊆ E) (f : A → Bool) :
    lost D f ≤ lost E f := card_le_card (filter_subset_filter _ h)

def enlarge (D : Finset (A × A)) (v : A) (S : Finset A) :=
  D ∪ S.image (fun x => (v,x))

theorem extension {D E : Finset (A × A)} (h : D ⊆ E) (f : A → Bool)
    (v : A) (S : Finset A) (newV : ∀ e ∈ D, e.1 ≠ v ∧ e.2 ≠ v) (fresh : v ∉ S) :
    ∃ g : A → Bool, lost (enlarge D v S) g ≤ lost E f + S.card / 2 := by
  have choice : ∃ c, (S.filter fun x => c = f x).card ≤ S.card / 2 := by
    have hsum : (S.filter fun x => true = f x).card +
        (S.filter fun x => false = f x).card = S.card := by
      have eq : (S.filter fun x => ¬ true = f x) = (S.filter fun x => false = f x) := by
        ext a
        cases e : f a <;> simp [e]
      simpa only [eq] using card_filter_add_card_filter_not (s := S) (fun x => true = f x)
    by_cases c : (S.filter fun x => true = f x).card ≤ S.card / 2
    · exact ⟨true,c⟩
    · exact ⟨false,by omega⟩
  obtain ⟨c,small⟩ := choice
  let g : A → Bool := fun x => if x = v then c else f x
  refine ⟨g,?_⟩
  let old := E.filter (fun e => f e.1 = f e.2)
  let more := (S.filter (fun x => c = f x)).image (fun x => (v,x))
  have sub : ((enlarge D v S).filter fun e => g e.1 = g e.2) ⊆ old ∪ more := by
    intro e he
    obtain ⟨inside,eq⟩ := mem_filter.mp he
    rcases mem_union.mp inside with edge | edge
    · obtain ⟨p,q⟩ := newV e edge
      exact mem_union_left _ (mem_filter.mpr ⟨h edge,by simpa [g,p,q] using eq⟩)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp edge
      have ne : x ≠ v := by rintro rfl; exact fresh hx
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,
        by simpa [g,ne] using eq⟩,rfl⟩)
  exact le_trans (card_le_card sub) (le_trans (card_union_le old more)
    (Nat.add_le_add_left (le_trans card_image_le small) _))

theorem parent_bound {D E : Finset (A × A)} (h : D ⊆ E) (f : A → Bool)
    (v : A) (S : Finset A) (newV : ∀ e ∈ D, e.1 ≠ v ∧ e.2 ≠ v) (fresh : v ∉ S)
    {target delta : ℕ} (minDeg : S.card ≤ delta + 1)
    (survivor : ∀ g, target ≤ lost (enlarge D v S) g) :
    target ≤ lost E f + (delta + 1)/2 := by
  obtain ⟨g,hg⟩ := extension h f v S newV fresh
  have := survivor g
  omega

theorem two_generations (b c d t u delta : ℕ)
    (first : c ≤ b + t/2) (second : d ≤ c + u/2)
    (a : t ≤ delta+1) (next : u ≤ t+1) : d ≤ b + (delta+1) := by omega

#print axioms monotone
#print axioms extension
#print axioms parent_bound
#print axioms two_generations
end CutExtension
