import Sharing.Scalar.Code

/-! # Either group can remove all masks

Each cross pair meets both groups. A common member supplies the same
anchor to either group. No knowledge of the remainder of the family
is needed to decode a group once it has arrived.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}
variable {F : Type} [Field F]
variable {s t β : F} {r r' : Seed F n d}

namespace Same

theorem output (a : Same T I s t r r') (m : e ∈ events T v) (hv : v ∈ I) :
    value T s r e = value T t r' e :=
  a _ hv (.inr (.inr e)) (by simp [places,m])

theorem old (a : Same T I s t r r') (g : Valid T d) (he : e ∈ T) (sub : e ⊆ I)
    (m : i ∈ prev e) : anchor T s r i = anchor T t r' i := by
  have hi := sub (in_prev.mp m).1
  by_cases b : Links T i
  · rw [linked b,linked b]
    exact a.output (main b) hi
  have p : Own T i d := ⟨g.before he m,b,lt_of_le_of_lt (in_prev.mp m).2 (last e).isLt⟩
  exact a i hi (.inl ()) (by simp [places,p])

theorem pad (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : e ∈ events T (last e)) (p : Edge n) (hp : p ∈ cross (left T e) (right T e))
    (obs : ∃ i ∈ p, i ∈ I) :
    r.2 p (cut d (slot T d p e)) = r'.2 p (cut d (slot T d p e)) := by
  have c := on_both m hp
  obtain ⟨i,x,j,y,ne,rfl⟩ := crossing.mp hp
  have di := early (mem_common.mp c i (by simp))
  have dj := early (mem_common.mp c j (by simp))
  obtain ⟨u,hu,z⟩ := obs
  have l := fits g hd c hu
  rcases (show u = i ∨ u = j by simpa using hu) with rfl|rfl
  · exact a _ z (.inr (.inl (_,j))) (by simp [places,partners,di,dj,ne.symm,l])
  · rw [pair_comm] at l ⊢
    exact a _ z (.inr (.inl (_,i))) (by simp [places,partners,di,dj,ne,l])

theorem amount_eq (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : e ∈ events T (last e)) (cover : left T e ⊆ I ∨ right T e ⊆ I) :
    amount T r e = amount T r' e := by
  apply sum_congr rfl
  intro p hp
  refine a.pad g hd m p hp ?_
  obtain ⟨i,x,j,y,_,rfl⟩ := crossing.mp hp
  rcases cover with l|l
  · exact ⟨i,by simp,l x⟩
  exact ⟨j,by simp,l y⟩

theorem ordinary (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : e ∈ events T (last e)) (sub : e ⊆ I) (neg : ¬Joint T e) : s = t := by
  have he := (in_back.mp (stored m)).1
  have l : left T e ⊆ I := by
    unfold left
    split
    · exact sub
    exact fun _ h ↦ sub (in_prev.mp h).1
  have eq := a.output m (sub (g.mem he))
  have same : (∑ i ∈ prev e, anchor T s r i) = ∑ i ∈ prev e, anchor T t r' i :=
    sum_congr rfl (fun _ hi ↦ a.old g he sub hi)
  rw [value,if_neg neg,value,if_neg neg,same,a.amount_eq g hd m (.inl l)] at eq
  exact add_right_cancel (sub_left_inj.mp eq)

theorem joint (a : Same T I s t r r') (g : Valid T d) (hd : 2 ≤ d)
    (m : e ∈ events T (last e)) (j : Joint T e)
    (sub : e ⊆ I ∨ mate T e ⊆ I) : s = t := by
  obtain ⟨u,v,_⟩ := joint_main j
  have he := (in_back.mp u).1
  obtain ⟨hf,ef⟩ := in_back.mp v
  have cover : left T e ⊆ I ∨ right T e ⊆ I := by
    rw [joint_left j,joint_right j]
    exact sub.imp (fun h _ m ↦ h (in_prev.mp m).1) (fun h _ m ↦ h (in_prev.mp m).1)
  have seen : last e ∈ I := by
    rcases sub with x|x
    · exact x (g.mem he)
    · have := x (g.mem hf)
      rwa [ef] at this
  have eq := a.output m seen
  have same : (∑ i ∈ left T e ∩ right T e, anchor T s r i) =
      ∑ i ∈ left T e ∩ right T e, anchor T t r' i := by
    rw [joint_left j,joint_right j]
    apply sum_congr rfl
    intro i hi
    obtain ⟨x,y⟩ := mem_inter.mp hi
    rcases sub with l|l
    · exact a.old g he l x
    · exact a.old g hf l y
  rw [value,if_pos j,value,if_pos j,same,a.amount_eq g hd m cover] at eq
  exact sub_left_inj.mp (sub_left_inj.mp eq)
end Same

theorem recover (g : Valid T d) (hd : 2 ≤ d) (win : wins T I)
    (a : Same T I s t r r') : s = t := by
  obtain ⟨e,he,sub⟩ := win
  by_cases m : e ∈ events T (last e)
  · by_cases j : Joint T e
    · exact a.joint g hd m j (.inl sub)
    exact a.ordinary g hd m sub j
  obtain ⟨j,eq⟩ := other he m
  exact a.joint g hd (joint_data j).1 j (.inr (eq.symm ▸ sub))

end
end Extra
