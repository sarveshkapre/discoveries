import Variation.Focus

/-!
# An upper bound for actual connected sets

No path certificate occurs in the statement. If the two current
roots differ, the branch of the first tree leading to the projection
of the second root carries the recursive call. Its complement is an
ordinary matched bush. We charge one such bush per step.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

variable {G : Net} {S V W : Vertices} {t u : Tree} {x y : Label}

theorem upper (dt : Draw G t V x) (du : Draw G u W y)
    (h : Linked G S) (ne : S.Nonempty) (st : S ⊆ V) (su : S ⊆ W) :
    (S.card:ℝ) ≤ U t u := by
  induction t using (measure Tree.order).wf.induction generalizing V x S with
  | h t ih =>
    by_cases hx : x ∈ S
    · obtain ⟨v,C,z,low,dv,sub,hz⟩ := focus du h su ne
      by_cases e : z = x
      · subst z
        have hit : (S.card:ℝ) ≤ R t v := Nat.cast_le.mpr (rooted_match dt dv h st sub hx).le
        exact (hit.trans (low.score t)).trans (walk_start (fun a => extend R u a) t)
      obtain ⟨a,b,A,B,w,c,rfl,da,db,p,wa⟩ := dt.branch (st hz) e
      have vs : S ⊆ B ∪ A := by rw [union_comm]; exact st
      have left := p.linked_left h st
      have right := p.flip.linked_left h vs
      have wb := disjoint_left.mp p.apart wa
      have gate (i) (hi : i ∈ S ∩ B) (j) (hj : j ∈ S) (e : j ∉ S ∩ B)
          (ad : G.Adj i j) : i = x := by
        have ma : j ∈ A := (mem_union.mp (st hj)).resolve_right
          (fun k => e (mem_inter.mpr ⟨hj,k⟩))
        exact (p.only ma (mem_inter.mp hi).2 ad.symm).2
      have mx : x ∈ S ∩ B := mem_inter.mpr ⟨hx,p.right⟩
      obtain ⟨v',J,down,dj,sj⟩ := focus_at dv h sub hz right inter_subset_left mx
        (fun j => (wb (mem_inter.mp j).2).elim) gate
      have paid : ((S ∩ B).card:ℝ) ≤ R b v' :=
        Nat.cast_le.mpr (rooted_match db dj right inter_subset_right sj mx).le
      have bush := (paid.trans ((low.trans down).score b)).trans
        (walk_branch c u)
      have tail := ih a c.left da left ⟨z,mem_inter.mpr ⟨hz,wa⟩⟩ inter_subset_right
        (Subset.trans inter_subset_left su)
      rw [parts st p.apart,Nat.cast_add,add_comm]
      exact (add_le_add bush tail).trans (walk_next (fun v => extend R u v) c)
    obtain ⟨z,hz⟩ := ne
    obtain ⟨a,b,A,B,w,c,rfl,da,_,p,wa⟩ := dt.branch (st hz)
      (by rintro rfl; exact hx hz)
    have tail := ih a c.left da h ⟨z,hz⟩ (p.all_left h st hz wa hx) su
    exact tail.trans ((le_add_of_nonneg_left ((R_nonneg _ _).trans
      (walk_start (fun v => R v _) u))).trans (walk_next (fun v => extend R u v) c))
  where
  walk_branch {t a b : Tree} (p : Cut t a b) (u : Tree) :
      extend R u b ≤ extend R u t := by
    have m (d : ℕ) (v : Tree) :
        traverse (fun z => R z b) d v ≤ traverse (fun z => R z t) d v := by
      induction d generalizing v with
      | zero => exact le_rfl
      | succ d ih =>
        rw [traverse,traverse]
        refine add_le_add ?_ (best_le (best_pos _ _) fun i hi =>
          (ih i.1).trans (le_best (fun j => traverse (fun z => R z t) d j.1) hi))
        rw [R_symm _ b,R_symm _ t]
        exact R_add_left p _
    exact m _ _

end Variation.Graph
