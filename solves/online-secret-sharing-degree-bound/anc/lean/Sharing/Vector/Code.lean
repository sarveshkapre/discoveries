import Sharing.Vector.Consistency
import Sharing.Scalar.Code

/-! # What the dealer computes at a block

A link takes the residual of its own group as the anchor. Every argument
of this recursion is strictly earlier. For pairs use the whole vector.
For triples use the appropriate projection of each vector residual.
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

open Extra (Own partners)
abbrev Seed (F : Type) (n d : ℕ) :=
  (Fin n → Vec F) × (Edge n → Fin (d+1) → Vec F)

def single (T : Family n) (v : Fin n) : Day n := ⟨first T v,first T v,first T v⟩

theorem single_time (h : Links T v) : time (single T v) = v := (in_back.mp h.member).2

theorem same_three (a : Occurs T e) (q : ¬e.Joint) : e.a = e.b ∧ e.a = e.c := by
  have k := not_not.mp q
  exact ⟨a.proper.resolve_right (fun w ↦ w.1 k),k⟩

theorem single_event (h : Links T v) : single T v ∈ batch T v := by
  obtain ⟨e,m,_⟩ := (partitions (back T v)).cover _ h.member
  have eq (A) (u : A ∈ e.members) := h.unique ((partitions (back T v)).inside _ m u)
  have x : e = single T v := by
    have u := eq e.a (by simp)
    have w := eq e.b (by simp)
    have z := eq e.c (by simp)
    cases e
    simp_all [single]
  rwa [←x]

theorem single_use (a : Occurs T e) (q : ¬e.Joint) (u : e.uses c) : c = .both := by
  have nt : ¬ e.Triple := fun ne ↦ ne (same_three a q).1
  simpa [Block.uses,nt] using u

def amount (T : Family n) (r : Seed F n d) (e : Day n) (c : Channel) :=
  ∑ p ∈ pairs T e c, r.2 p (cut d (slot T d p e))

theorem earlier (a : Links T v) (m : i ∈ prev (first T v)) : i < v :=
  (in_prev.mp m).2.trans_eq (in_back.mp a.member).2

def anchor (T : Family n) (s : Vec F) (r : Seed F n d) (v : Fin n) : Vec F :=
  if _a : Links T v then s + amount T r (single T v) .both -
    ∑ i ∈ (prev (first T v)).attach, anchor T s r i.val
  else r.1 v
termination_by v.val
decreasing_by exact earlier _a i.property

def value (T : Family n) (s : Vec F) (r : Seed F n d) (e : Day n) (c : Channel) : Vec F :=
  if e.Joint then s - (∑ i ∈ L T e c ∩ R T e c, anchor T s r i) - amount T r e c
  else s + amount T r e c - ∑ i ∈ prev e.a, anchor T s r i

theorem linked (h : Links T v) (s : Vec F) (r : Seed F n d) :
    anchor T s r v = value T s r (single T v) .both := by
  have z : ¬(single T v).Joint := fun j ↦ j rfl
  rw [anchor,dif_pos h,value,if_neg z,sum_attach]
  rfl

theorem fresh (a : ¬Links T v) (s : Vec F) (r : Seed F n d) :
    anchor T s r v = r.1 v := by rw [anchor,dif_neg a]

/-- This spelling exposes exactly the information in the packet. -/
structure Same (T : Family n) (I : Edge n) (s t : Vec F) (r r' : Seed F n d) : Prop where
  own : ∀ v ∈ I, Own T v d → r.1 v = r'.1 v
  pair : ∀ v ∈ I, ∀ i ∈ partners v, ∀ j < count T d v,
    r.2 {v,i} (cut d j) = r'.2 {v,i} (cut d j)
  outputs : ∀ v ∈ I, ∀ e ∈ batch T v, ∀ c, e.uses c →
    c.project (value T s r e c) = c.project (value T t r' e c)

end
end VectorSharing
