import Sharing.Vector.Code

/-! # Recovery in each group

A group reads one endpoint of every included pair. In a triangle it
uses the two projections on the two sides that meet that group.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {F : Type} [Field F]
variable {s t β : Vec F} {r r' : Seed F n d}
open Extra (Own partners)

namespace Same

theorem old (a : Same T I s t r r') (g : Valid T d) (he : A ∈ T) (sub : A ⊆ I)
    (m : i ∈ prev A) : anchor T s r i = anchor T t r' i := by
  have hi := sub (in_prev.mp m).1
  by_cases b : Links T i
  · rw [linked b,linked b]
    exact a.outputs _ hi _ (single_event b) .both (by simp [Block.uses,single,Block.Triple])
  rw [fresh b,fresh b]
  exact a.own i hi ⟨g.before he m,b,lt_of_le_of_lt (in_prev.mp m).2 (last A).isLt⟩

theorem pad (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : Occurs T e) (p : Edge n) (hp : p ∈ pairs T e c)
    (obs : ∃ i ∈ p, i ∈ I) :
    r.2 p (cut d (slot T d p e)) = r'.2 p (cut d (slot T d p e)) := by
  have q := at_date m hp
  obtain ⟨i,x,j,y,ne,rfl⟩ := Extra.crossing.mp (mem_filter.mp hp).1
  have di := early (mem_common.mp q i (by simp))
  have dj := early (mem_common.mp q j (by simp))
  obtain ⟨u,hu,z⟩ := obs
  have h := fits g hd q hu
  rcases (show u = i ∨ u = j by simpa using hu) with rfl|rfl
  · exact a.pair _ z j (by simp [partners,di,dj,ne.symm]) _ h
  rw [pair_comm] at h ⊢
  exact a.pair _ z i (by simp [partners,di,dj,ne]) _ h

theorem amount_eq (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : Occurs T e) (cover : L T e c ⊆ I ∨ R T e c ⊆ I) :
    amount T r e c = amount T r' e c := by
  apply sum_congr rfl
  intro p hp
  refine a.pad g hd m p hp ?_
  obtain ⟨i,x,j,y,_,rfl⟩ := Extra.crossing.mp (mem_filter.mp hp).1
  rcases cover with l|l
  · exact ⟨i,by simp,l x⟩
  exact ⟨j,by simp,l y⟩

theorem ordinary (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : Occurs T e) (q : ¬ e.Joint) (sub : e.a ⊆ I) : s = t := by
  have he := (m.part (A:=e.a) (by simp)).1
  have left : L T e .both ⊆ I := by
    change side T e e.a ⊆ I
    unfold side
    split
    · exact sub
    exact fun _ h ↦ sub (in_prev.mp h).1
  have u : e.uses .both := by
    have z : ¬e.Triple := fun ne ↦ ne (same_three m q).1
    simp [Block.uses,z]
  have eq := a.outputs _ (show time e ∈ I from sub (g.mem he)) e m _ u
  have same : (∑ i ∈ prev e.a, anchor T s r i) = ∑ i ∈ prev e.a, anchor T t r' i :=
    sum_congr rfl (fun _ hi ↦ a.old g he sub hi)
  rw [Channel.project_both,Channel.project_both,value,if_neg q,value,if_neg q,
    same,a.amount_eq g hd m (.inl left)] at eq
  exact add_right_cancel (sub_left_inj.mp eq)

theorem projection (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : Occurs T e) (q : e.Joint) (u : e.uses c)
    (sub : e.left c ⊆ I ∨ e.right c ⊆ I) : c.project s = c.project t := by
  have l : L T e c = prev (e.left c) := if_neg (m.distinct q)
  have b : R T e c = prev (e.right c) := if_neg (m.distinct q)
  have cover : L T e c ⊆ I ∨ R T e c ⊆ I := by
    rw [l,b]
    exact sub.imp (fun h _ y ↦ h (in_prev.mp y).1) (fun h _ y ↦ h (in_prev.mp y).1)
  obtain ⟨he,te⟩ := m.part (e.left_mem c)
  obtain ⟨hf,tf⟩ := m.part (e.right_mem c)
  have v : time e ∈ I := by
    rcases sub with x|x
    · exact te ▸ x (g.mem he)
    exact tf ▸ x (g.mem hf)
  have same : (∑ i ∈ L T e c ∩ R T e c, anchor T s r i) =
      ∑ i ∈ L T e c ∩ R T e c, anchor T t r' i := by
    rw [l,b]
    apply sum_congr rfl
    intro i hi
    rcases sub with x|x
    · exact a.old g he x (mem_inter.mp hi).1
    exact a.old g hf x (mem_inter.mp hi).2
  have eq := a.outputs _ v _ m c u
  simpa only [value,if_pos q,map_sub,same,a.amount_eq g hd m cover,
    sub_left_inj] using eq
end Same

theorem recover (g : Valid T d) (hd : 2 ≤ d) (win : wins T I)
    (a : Same T I s t r r') : s = t := by
  obtain ⟨A,he,sub⟩ := win
  obtain ⟨e,h,u⟩ := (partitions (back T (last A))).cover _ (in_back.mpr ⟨he,rfl⟩)
  have m := Occurs.of_batch h
  by_cases q : e.Joint
  · have recover {c : Channel} := a.projection (c:=c) g hd m q
    by_cases tr : e.Triple
    · have see (c) (z : c ≠ Channel.both) : e.uses c := by simp [Block.uses,tr,z]
      rcases Block.has.mp u with rfl|rfl|rfl
      · exact Channel.identify (c:=.ab) (k:=.ac) (by decide)
          (recover (see .ab (by decide)) (.inl sub)) (recover (see .ac (by decide)) (.inl sub))
      · exact Channel.identify (c:=.ab) (k:=.bc) (by decide)
          (recover (see .ab (by decide)) (.inr sub)) (recover (see .bc (by decide)) (.inl sub))
      exact Channel.identify (c:=.ac) (k:=.bc) (by decide)
        (recover (see .ac (by decide)) (.inr sub)) (recover (see .bc (by decide)) (.inr sub))
    have see : e.uses .both := by simp [Block.uses,tr]
    refine recover see ?_
    have eq := not_not.mp tr
    rcases Block.has.mp u with rfl|rfl|rfl
    · exact .inl sub
    · exact .inl (show e.a ⊆ I by rwa [eq])
    exact .inr sub
  rw [Block.one m.proper q,mem_singleton] at u
  exact a.ordinary g hd m q (u ▸ sub)

end
end VectorSharing
