import Sharing.Vector.Code

/-! # Translating the original seed

The existence of a solution to the projected equations is enough.
Its entries change the independent pair masks. All linked anchors
then acquire their prescribed changes in chronological order.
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

variable {f : Cell n → Vec F}

def inc (I : Edge n) (β : Vec F) (i : Fin n) := if i ∈ I then 0 else β

def change (I : Edge n) (β : Vec F) (f : Cell n → Vec F) (d : ℕ) : Seed F n d :=
  (inc I β,fun p j ↦ f (p,j.val))

omit [NeZero n] in
theorem total (I A : Edge n) (β : Vec F) : ∑ i ∈ A, inc I β i = #(A \ I) • β := by
  have h : A \ I = A.filter (fun i ↦ i ∉ I) := by ext; simp
  rw [h,←sum_const, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ I <;> simp [inc,m]

theorem mask_moves (a : Remedy T I d β f) (h : Active T I e c) (hd : 2 ≤ d) (r : Seed F n d) :
    c.project (amount T (r + change I β f d) e c) =
      c.project (amount T r e c) + c.project (demand T I β e c) := by
  rw [←a.2 e c h,←map_add,amount,amount,←sum_add_distrib]
  apply congrArg c.project
  apply sum_congr rfl
  intro p _
  have less : slot T d p e < d := by unfold slot; omega
  simp only [change,Prod.snd_add,Pi.add_apply,cell,cut,dif_pos less]

theorem ordinary_bill (g : Valid T d) (a : Active T I e .both) (neg : ¬e.Joint) (β : Vec F) :
    β + demand T I β e .both = (∑ i ∈ prev e.a, inc I β i) + inc I β (time e) := by
  have eq := on_diagonal neg a
  simp only [demand,if_neg neg,sides,←eq,inter_self,←total,add_sub_cancel]
  change (∑ i ∈ side T e e.a, inc I β i) = _
  by_cases l : Links T (time e)
  · have m := g.mem (a.1.part (A:=e.a) (by simp)).1
    rw [side,if_pos l,prev,time,sum_erase_add _ _ m]
  have z : inc I β (time e) = 0 := if_pos (a.2.2.resolve_right l)
  rw [side,if_neg l,z,add_zero]

theorem ordinary_moves (g : Valid T d) (hd : 2 ≤ d)
    (a : Remedy T I d β f) (h : Active T I e .both) (neg : ¬e.Joint)
    (s : Vec F) (r : Seed F n d)
    (prior : ∀ i ∈ prev e.a,
      anchor T (s+β) (r+change I β f d) i = anchor T s r i + inc I β i) :
    value T (s+β) (r+change I β f d) e .both =
      value T s r e .both + inc I β (time e) := by
  have k := ordinary_bill g h neg β
  have t := mask_moves a h hd r
  simp only [Channel.project_both] at t
  rw [value,if_neg neg,value,if_neg neg,t,sum_congr (s₂:=prev e.a) rfl prior,sum_add_distrib]
  rw [show demand T I β e .both = _ from eq_sub_of_add_eq' k]
  abel

theorem anchor_moves (g : Valid T d) (hd : 2 ≤ d) (a : Remedy T I d β f)
    (s : Vec F) (r : Seed F n d) (v : Fin n) :
    anchor T (s+β) (r+change I β f d) v = anchor T s r v + inc I β v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases h : Links T v
    · have k : Active T I (single T v) .both := by
        refine ⟨Occurs.of_batch (single_event h),by simp [Block.uses,Block.Triple,single],.inr ?_⟩
        rwa [single_time h]
      have step := ordinary_moves g hd a k (fun j ↦ j rfl) s r
        (fun _ hi ↦ ih _ (earlier h hi))
      rw [linked h,linked h]
      rwa [single_time h] at step
    rw [fresh h,fresh h]; rfl

theorem joint_moves (g : Valid T d) (hd : 2 ≤ d)
    (a : Remedy T I d β f) (h : Active T I e c) (j : e.Joint)
    (s : Vec F) (r : Seed F n d) :
    c.project (value T (s+β) (r+change I β f d) e c) = c.project (value T s r e c) := by
  let A := L T e c ∩ R T e c
  have bill : demand T I β e c = β - ∑ i ∈ A, inc I β i := by
    rw [demand,if_pos j,total]; rfl
  have shift :
      ∑ i ∈ A, anchor T (s+β) (r+change I β f d) i =
      (∑ i ∈ A, anchor T s r i) + ∑ i ∈ A, inc I β i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ anchor_moves g hd a s r i
  rw [value,if_pos j,value,if_pos j,shift,map_sub,mask_moves a h hd,bill]
  simp only [map_sub,map_add,A]
  abel

theorem private_view (g : Valid T d) (hd : 2 ≤ d) (a : Remedy T I d β f)
    (s : Vec F) (r : Seed F n d) : Same T I s (s+β) r (r+change I β f d) := by
  constructor
  · intro v hv _
    simp [change,inc,hv]
  · intro v hv i _ j _
    simp only [change,Prod.snd_add,Pi.add_apply,a.1 {v,i} v (by simp) hv,add_zero]
  intro v hv e m c u
  have seen : time e ∈ I := by rwa [starts m]
  have h : Active T I e c := ⟨Occurs.of_batch m,u,.inl seen⟩
  by_cases j : e.Joint
  · exact (joint_moves g hd a h j s r).symm
  obtain rfl := single_use h.1 j u
  have eq := ordinary_moves g hd a h j s r (fun i _ ↦ anchor_moves g hd a _ _ i)
  rw [eq,inc,if_pos seen,add_zero]

theorem hide (g : Valid T d) (hd : 2 ≤ d) (no : ¬wins T I) (s t : Vec F) :
    ∃ u : Seed F n d, ∀ r, Same T I s t r (r+u) := by
  obtain ⟨f,a⟩ := repair g hd no (t-s)
  refine ⟨change I (t-s) f d,fun r ↦ ?_⟩
  simpa only [add_sub_cancel] using private_view g hd a s r

end
end VectorSharing
