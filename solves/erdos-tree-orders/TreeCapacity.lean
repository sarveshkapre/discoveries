import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Two capacity arguments. A clique of disjoint demands consumes the sum
of the demands. Bounds on omitted neighbors give a greedy transversal.
-/

namespace TreeCapacity
open Finset

variable {A B : Type} [DecidableEq B]

theorem disjoint_cost (S : Finset B) (I : Finset A) (N : A → Finset B)
    (inside : ∀ i ∈ I, N i ⊆ S)
    (apart : (I : Set A).PairwiseDisjoint N) :
    ∑ i ∈ I, (N i).card ≤ S.card := by
  rw [← card_biUnion apart]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hx
  exact inside i hi hi'

theorem common_choices (L : Finset B) (I : Finset A) (N : A → Finset B)
    (n : ℕ) (cost : n + ∑ i ∈ I, (L \ N i).card ≤ L.card) :
    n ≤ (L.filter (fun y => ∀ i ∈ I, y ∈ N i)).card := by
  let U := I.biUnion (fun i => L \ N i)
  have bound : U.card ≤ ∑ i ∈ I, (L \ N i).card := card_biUnion_le
  have keep : L \ U ⊆ L.filter (fun y => ∀ i ∈ I, y ∈ N i) := by
    intro y hy
    obtain ⟨hy', miss⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨hy',?_⟩
    intro i hi
    by_contra h
    exact miss (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hy',h⟩⟩)
  have small := card_le_card keep
  have rest : L.card - U.card ≤ (L \ U).card := le_card_sdiff _ _
  omega

theorem representatives (n : ℕ) (V : Fin n → Finset B)
    (counts : ∀ i, i.val < (V i).card) :
    ∃ f : Fin n → B, Function.Injective f ∧ ∀ i, f i ∈ V i := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,hf,hv⟩ := ih (fun i => V i.castSucc) (fun i => counts i.castSucc)
    have lt : (univ.image f).card < (V (Fin.last n)).card := by
      refine lt_of_le_of_lt card_image_le ?_
      simpa using counts (Fin.last n)
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
    have diff (i : Fin n) : f i ≠ y :=
      fun h => fresh (mem_image.mpr ⟨i,mem_univ _,h⟩)
    let g : Fin (n+1) → B := Fin.lastCases (motive := fun _ => B) y f
    have old (i : Fin n) : g i.castSucc = f i := by simp [g]
    have last : g (Fin.last n) = y := by simp [g]
    refine ⟨g, ?_, ?_⟩
    · intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact fun _ => rfl
      · simp [last, old, Ne.symm (diff _)]
      · simp [last, old, diff]
      · intro eq
        rw [old, old] at eq
        exact congrArg Fin.castSucc (hf eq)
    · intro i
      induction i using Fin.lastCases
      · rwa [last]
      · rw [old]; exact hv _

theorem place_color (L : Finset B) (N : A → Finset B) (n : ℕ)
    (I : Fin n → Finset A)
    (cost : ∀ j, j.val + 1 + ∑ i ∈ I j, (L \ N i).card ≤ L.card) :
    ∃ f : Fin n → B, Function.Injective f ∧
        ∀ j, f j ∈ L ∧ ∀ i ∈ I j, f j ∈ N i := by
  obtain ⟨f,hf,ok⟩ := representatives n
    (fun j => L.filter (fun y => ∀ i ∈ I j, y ∈ N i))
    (fun j => common_choices L (I j) N (j.val+1) (cost j))
  exact ⟨f,hf,fun j => mem_filter.mp (ok j)⟩

#print axioms disjoint_cost
#print axioms common_choices
#print axioms representatives
#print axioms place_color

end TreeCapacity
