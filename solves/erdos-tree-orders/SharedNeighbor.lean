import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union

/-!
The shared-neighbor rule used by the finite search. T and G are lists of
neighbors, with symmetry and the needed loop exclusion stated explicitly.
No acyclicity is needed once the omitted vertices are pendant.
-/

namespace SharedNeighbor

open Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (T : A → Finset A) (G : B → Finset B)

def Good (D : Finset A) (f : A → B) : Prop :=
  Set.InjOn f (D : Set A) ∧
  ∀ u ∈ D, ∀ v ∈ D, v ∈ T u → f v ∈ G (f u)

def Copies : Prop :=
  ∃ f : A → B, Function.Injective f ∧ ∀ u v, v ∈ T u → f v ∈ G (f u)

theorem insert_vertex (symT : ∀ u v, v ∈ T u → u ∈ T v)
    (symG : ∀ u v, v ∈ G u → u ∈ G v)
    {D : Finset A} {f : A → B} {x : A} {y : B}
    (good : Good T G D f) (fresh : x ∉ D) (free : y ∉ D.image f)
    (loop : x ∉ T x) (links : ∀ w ∈ D, w ∈ T x → f w ∈ G y) :
    ∃ g, Good T G (insert x D) g ∧ ∀ w ∈ D, g w = f w := by
  let g := fun w => if w = x then y else f w
  have orig : ∀ w ∈ D, g w = f w := by
    intro w hw
    have ne : w ≠ x := by rintro rfl; exact fresh hw
    simp [g, ne]
  have atx : g x = y := by simp [g]
  refine ⟨g, ⟨?_, ?_⟩, orig⟩
  · intro u hu v hv he
    change u ∈ insert x D at hu
    change v ∈ insert x D at hv
    rcases mem_insert.mp hu with rfl|hud <;> rcases mem_insert.mp hv with rfl|hvd
    · rfl
    · rw [atx, orig v hvd] at he
      exact (free (mem_image.mpr ⟨v,hvd,he.symm⟩)).elim
    · rw [atx, orig u hud] at he
      exact (free (mem_image.mpr ⟨u,hud,he⟩)).elim
    · rw [orig u hud, orig v hvd] at he
      exact good.1 hud hvd he
  · intro u hu v hv he
    rcases mem_insert.mp hu with rfl|hud <;> rcases mem_insert.mp hv with rfl|hvd
    · exact (loop he).elim
    · rw [atx, orig v hvd]
      exact links v hvd he
    · rw [atx, orig u hud]
      exact symG _ _ (links u hud (symT _ _ he))
    · rw [orig u hud, orig v hvd]
      exact good.2 u hud v hvd he

variable [Fintype A]

theorem restore (symT : ∀ u v, v ∈ T u → u ∈ T v)
    (symG : ∀ u v, v ∈ G u → u ∈ G v)
    {D : Finset A} {f : A → B}
    (good : Good T G D f)
    (leaf : ∀ u ∉ D, ∃ w ∈ D, (∀ v ∈ T u, v = w) ∧ Fintype.card A ≤ (G (f w)).card) :
    Copies T G := by
  have grow (U : Finset A) (out : ∀ z ∈ U, z ∉ D) :
      ∃ g, Good T G (D ∪ U) g ∧ ∀ z ∈ D, g z = f z := by
    induction U using Finset.induction_on with
    | empty =>
      rw [union_empty]
      exact ⟨f,good,fun _ _ => rfl⟩
    | @insert x U hx ih =>
      have outside := out x (mem_insert_self x U)
      obtain ⟨g, hg, fixed⟩ := ih (fun z hz => out z (mem_insert_of_mem hz))
      obtain ⟨w, hw, one, many⟩ := leaf x outside
      have newx : x ∉ D ∪ U := by simp [outside, hx]
      have lt : ((D ∪ U).image g).card < (G (f w)).card := by
        refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ many)
        rw [← card_univ]
        exact card_lt_card (ssubset_iff_of_subset (subset_univ _ ) |>.mpr
          ⟨x, mem_univ _, newx⟩)
      obtain ⟨y, hy, free⟩ := exists_mem_notMem_of_card_lt_card lt
      have loop : x ∉ T x := by
        intro e
        exact outside ((one x e).symm ▸ hw)
      have links : ∀ v ∈ D ∪ U, v ∈ T x → g v ∈ G y := by
        intro v _ ev
        rw [one v ev, fixed w hw]
        exact symG _ _ hy
      obtain ⟨h, hh, keep⟩ := insert_vertex T G symT symG hg newx free loop links
      rw [union_insert]
      exact ⟨h,hh,fun v hv => (keep v (mem_union_left _ hv)).trans (fixed v hv)⟩
  obtain ⟨f', hf', _⟩ := grow (univ \ D) (fun _ h => (mem_sdiff.mp h).2)
  have all : D ∪ (univ \ D) = univ := by ext; simp
  rw [all] at hf'
  exact ⟨f', fun _ _ h => hf'.1 (mem_univ _) (mem_univ _) h,
    fun u v => hf'.2 u (mem_univ _) v (mem_univ _)⟩

theorem forced_disjoint (symT : ∀ u v, v ∈ T u → u ∈ T v)
    (symG : ∀ u v, v ∈ G u → u ∈ G v)
    {D : Finset A} {f : A → B} {x a b : A} {S : Finset B}
    (absent : ¬Copies T G) (good : Good T G D f)
    (noLow : Disjoint (D.image f) S)
    (out : x ∉ D) (ha : a ∈ D) (hb : b ∈ D) (two : T x = {a,b})
    (leaf : ∀ u ∉ insert x D, ∃ w ∈ D, (∀ v ∈ T u, v = w) ∧ Fintype.card A ≤ (G (f w)).card) :
    Disjoint (G (f a) ∩ S) (G (f b) ∩ S) := by
  apply disjoint_left.mpr
  intro y hx hy
  have free := disjoint_left.mp noLow
  have yn : y ∉ D.image f := fun h => free h (mem_inter.mp hx).2
  have loop : x ∉ T x := by
    rw [two]
    simp only [mem_insert, mem_singleton]
    rintro (rfl|rfl)
    · exact out ha
    · exact out hb
  have links : ∀ w ∈ D, w ∈ T x → f w ∈ G y := by
    intro w _ hw
    rw [two] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact symG _ _ (mem_inter.mp hx).1
    · exact symG _ _ (mem_inter.mp hy).1
  obtain ⟨g, hg, keep⟩ := insert_vertex T G symT symG good out yn loop links
  apply absent
  apply restore T G symT symG hg
  intro u hu
  obtain ⟨w, hw, one, many⟩ := leaf u hu
  exact ⟨w, mem_insert_of_mem hw, one, by rwa [keep w hw]⟩

#print axioms insert_vertex
#print axioms restore
#print axioms forced_disjoint

end SharedNeighbor
