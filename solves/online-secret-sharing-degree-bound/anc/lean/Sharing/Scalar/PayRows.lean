import Sharing.Scalar.SameSupport

/-! # The value required by each row

A clique missing m members needs (m−1)β. A joint row with c common
missing members needs (1−c)β. The only rigid grids are disjoint. If
a rigid clique and a rigid grid have the same support, each consists
of a single edge. Thus their targets agree as well.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}

variable {x : Cell n} {F : Type} [Field F]

def demand (T : Family n) (I e : Edge n) (β : F) : F :=
  let m := #((left T e \ I) ∩ (right T e \ I))
  if Joint T e then β - m * β else m * β - β

def target (T : Family n) (I : Edge n) (β : F) (e : Edge n) : F :=
  if Active T I e then demand T I e β else 0

theorem empty_target (no : ¬ wins T I) (β : F) (e : Edge n) (empty : ¬(row T I d e).Nonempty) :
    target T I β e = 0 := by
  unfold target
  split
  · next a =>
    obtain ⟨l,r⟩ := active_sides no a
    have z := no_pair l r (fun ⟨p,h⟩ ↦ empty ⟨cell T d e p,entry.mpr ⟨a,h,rfl⟩⟩)
    simp [demand,z]
  rfl

theorem grid_due (g : Valid T d) (hd : 2 ≤ d) (a : ¬Single (row T I d) e)
    (u : x ∈ row T I d e) (j : Joint T e) (β : F) : target T I β e = β := by
  have z := disjoint_iff_inter_eq_empty.mp (separated g hd a u j)
  simp [target,(entry.mp u).1,demand,j,z]

theorem clique_due (a : Active T I e) (neg : ¬Joint T e) (β : F) :
    target T I β e = (#(left T e \ I) : F) * β - β := by
  have z : right T e = left T e := if_neg neg
  simp [target,a,demand,neg,z]

theorem mixed_due (g : Valid T d) (hd : 2 ≤ d) (a : ¬Single (row T I d) e)
    (b : ¬Single (row T I d) f) (u : x ∈ row T I d e) (w : x ∈ row T I d f)
    (neg : ¬Joint T e) (j : Joint T f) (β : F) :
    target T I β e = target T I β f := by
  have eq := same_pairs g hd a b u w
  have ne : (hidden T I e).Nonempty := ⟨_,(entry.mp u).2.1⟩
  have z : right T e = left T e := if_neg neg
  rw [hidden,z] at ne eq
  have two := only_edge ne eq (separated g hd b w j)
  rw [clique_due (entry.mp u).1 neg, grid_due g hd b w j,two,Nat.cast_ofNat]
  ring

theorem compatible (g : Valid T d) (hd : 2 ≤ d) (β : F)
    (a : ¬Single (row T I d) e) (b : ¬Single (row T I d) f)
    (u : x ∈ row T I d e) (w : x ∈ row T I d f) :
    target T I β e = target T I β f := by
  by_cases j : Joint T e
  · by_cases k : Joint T f
    · rw [grid_due g hd a u j,grid_due g hd b w k]
    exact (mixed_due g hd b a w u k j β).symm
  by_cases k : Joint T f
  · exact mixed_due g hd a b u w j k β
  have e1 := support (show (hidden T I e).Nonempty from ⟨_,(entry.mp u).2.1⟩)
  have e2 := support (show (hidden T I f).Nonempty from ⟨_,(entry.mp w).2.1⟩)
  have z : right T e = left T e := if_neg j
  have z' : right T f = left T f := if_neg k
  have s := congrArg (fun L : Family n ↦ L.biUnion id) (same_pairs g hd a b u w)
  simp only [hidden,e1,e2] at s
  simp only [z,z',union_idempotent] at s
  rw [clique_due (entry.mp u).1 j,clique_due (entry.mp w).1 k,s]

/-- Finitely many pad shifts. Observed holders see no change at any slot. -/
def Remedy (T : Family n) (I : Edge n) (d : ℕ) (β : F) (r : Cell n → F) :=
  (∀ p, ∀ i ∈ p, i ∈ I → ∀ j, r (p,j) = 0) ∧
  ∀ e, Active T I e → (∑ p ∈ cross (left T e) (right T e), r (cell T d e p)) =
    demand T I e β

theorem repair (g : Valid T d) (hd : 2 ≤ d) (no : ¬ wins T I) (β : F) :
    ∃ r, Remedy T I d β r := by
  obtain ⟨r,solve,out⟩ := balance_rows _ (rigid g hd I) (target T I β)
    (empty_target no β) (fun _ _ a b _ u w ↦ compatible g hd β a b u w)
  have fixed (p : Edge n) (j : ℕ) (hit : ¬∀ i ∈ p, i ∉ I) : r (p,j) = 0 := by
    apply out
    intro e h
    have m : p ∈ hidden T I e := (entry.mp h).2.1
    rw [hidden,remaining] at m
    exact hit (mem_filter.mp m).2
  refine ⟨r, fun p i hi h j ↦ fixed _ _ (fun all ↦ all i hi h), ?_⟩
  intro e a
  have z := solve e
  rw [row,if_pos a,target,if_pos a,sum_image] at z
  · rw [←z,hidden,remaining]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp outp
    exact fixed _ _ (fun h ↦ outp (mem_filter.mpr ⟨hp,h⟩))
  · intro p _ q _ eq
    exact congrArg Prod.fst eq

end
end Extra
