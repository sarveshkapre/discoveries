import Mathlib

/-! If all transversals are blocked, some pair of list sizes has
    product at most the number of forbidden pairs. -/
namespace ListProduct
open Finset
variable {I V E : Type*} [DecidableEq I] [Fintype I]

def hit (s : I → Finset V) (i j : I) (u v : V) (a : I) : Finset V :=
  if a = i then {u} else if a = j then {v} else s a

theorem count (s : I → Finset V) (i j : I) (h : i ≠ j) (u v : V) :
    (Fintype.piFinset (hit s i j u v)).card * ((s i).card * (s j).card)
      = (Fintype.piFinset s).card := by
  classical
  rw [Fintype.card_piFinset,Fintype.card_piFinset]
  let b : Finset I := {i,j}
  have e : (∏ a ∈ b, (s a).card) = (s i).card * (s j).card := by simp [b,h]
  have f : (∏ a ∈ b, (hit s i j u v a).card) = 1 := by simp [b,h,h.symm,hit]
  have g : (∏ a ∈ univ \ b, (hit s i j u v a).card) =
       ∏ a ∈ univ \ b, (s a).card := by
    refine prod_congr rfl ?_
    intro a ha
    have hn := (mem_sdiff.mp ha).2
    simp only [b,mem_insert,mem_singleton,not_or] at hn
    simp [hit,hn.1,hn.2]
  rw [← prod_sdiff (f := fun a => (hit s i j u v a).card) (subset_univ b),g,f,mul_one,← e]
  exact prod_sdiff (subset_univ b)

theorem blocking (s : I → Finset V) (pos : ∀ i, (s i).Nonempty)
    (edges : Finset E) (a b : E → I) (u v : E → V)
    (distinct : ∀ e ∈ edges, a e ≠ b e)
    (all_blocked : ∀ x : I → V, (∀ i, x i ∈ s i) →
        ∃ e ∈ edges, x (a e) = u e ∧ x (b e) = v e) :
    ∃ e ∈ edges, (s (a e)).card * (s (b e)).card ≤ edges.card := by
  classical
  let H := fun e => Fintype.piFinset (hit s (a e) (b e) (u e) (v e))
  let n := (Fintype.piFinset s).card
  have hn : 0 < n := by
    unfold n
    rw [Fintype.card_piFinset]
    exact Finset.prod_pos (fun i _ => Finset.card_pos.mpr (pos i))
  have sub : Fintype.piFinset s ⊆ edges.biUnion H := by
    intro x hx
    have hx' := Fintype.mem_piFinset.mp hx
    obtain ⟨e,he,ha,hb⟩ := all_blocked x hx'
    refine mem_biUnion.mpr ⟨e,he,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    unfold hit
    split_ifs with hi hj
    · subst i; exact mem_singleton.mpr ha
    · subst i; exact mem_singleton.mpr hb
    · exact hx' i
  by_contra! h
  have star : n ≤ ∑ e ∈ edges, (H e).card :=
    (card_le_card sub).trans card_biUnion_le
  have bound : n*(edges.card+1) ≤ edges.card*n := by
    calc
      _ ≤ (∑ e ∈ edges, (H e).card)*(edges.card+1) := Nat.mul_le_mul_right _ star
      _ = ∑ e ∈ edges, (H e).card*(edges.card+1) := sum_mul ..
      _ ≤ ∑ _e ∈ edges, n := by
        refine sum_le_sum ?_
        intro e he
        exact (Nat.mul_le_mul_left (H e).card (h e he)).trans_eq
          (count s (a e) (b e) (distinct e he) (u e) (v e))
      _ = _ := by simp
  rw [mul_add,mul_one,mul_comm n] at bound
  omega

#print axioms count
#print axioms blocking
end ListProduct
