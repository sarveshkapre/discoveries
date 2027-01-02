import Sharing.Model.Reserves

/-! # A public partition of every batch

A triple (a,b,c) with repetitions represents a singleton (a,a,a),
a pair (a,a,c), or a true triple. Starting from at least two groups
we can partition them completely into pairs and triples. The choice
is a function of the batch alone.
-/
namespace VectorSharing
open Finset
noncomputable section
open scoped Classical

structure Block (α : Type) where
  a : α
  b : α
  c : α
deriving DecidableEq, Fintype

variable {α : Type} [DecidableEq α]

namespace Block
def members (e : Block α) : Finset α := {e.a, e.b, e.c}
def Proper (e : Block α) := e.a = e.b ∨ (e.a ≠ e.c ∧ e.b ≠ e.c)
def Triple (e : Block α) := e.a ≠ e.b
def Joint (e : Block α) := e.a ≠ e.c

@[simp] theorem has {x : α} {e : Block α} :
    x ∈ e.members ↔ x = e.a ∨ x = e.b ∨ x = e.c := by simp [members]

theorem one {e : Block α} (p : e.Proper) (h : ¬e.Joint) : e.members = {e.a} := by
  have u := not_not.mp h
  have v := p.resolve_right (fun w ↦ w.1 u)
  simp [members,u,show e.c = e.b from u.symm.trans v]

theorem sizes {e : Block α} (p : e.Proper) :
    #e.members = if e.Triple then 3 else if e.Joint then 2 else 1 := by
  by_cases a : e.a = e.b
  · by_cases c : e.a = e.c
    · simp [members,Triple,Joint,←a,←c]
    simp [members,Triple,Joint,←a,c]
  obtain ⟨u,v⟩ := p.resolve_left a
  simp [members,Triple,a,u,v]
end Block

structure Partition (A : Finset α) (B : Finset (Block α)) : Prop where
  proper : ∀ e ∈ B, e.Proper
  large : ∀ e ∈ B, e.Joint ∨ #A = 1
  inside : ∀ e ∈ B, e.members ⊆ A
  cover : ∀ x ∈ A, ∃ e ∈ B, x ∈ e.members
  separate : ∀ e ∈ B, ∀ f ∈ B, ∀ x ∈ e.members, x ∈ f.members → e = f

namespace Partition

theorem singleton {e : Block α} (p : e.Proper) :
    Partition e.members {e} := by
  refine ⟨by simpa, ?_, by simp, by simp, by simp⟩
  intro f h
  rw [mem_singleton.mp h]
  by_cases j : e.Joint
  · exact .inl j
  exact .inr (by rw [Block.one p j,card_singleton])

theorem extend {A : Finset α} {B : Finset (Block α)} {e : Block α}
    (p : e.Proper) (j : e.Joint) (sub : e.members ⊆ A)
    (size : 2 ≤ #(A \ e.members)) (q : Partition (A \ e.members) B) :
    Partition A (insert e B) := by
  have out (f) (h : f ∈ B) {x} (m : x ∈ f.members) : x ∉ e.members :=
    (mem_sdiff.mp (q.inside _ h m)).2
  constructor
  · simpa only [forall_mem_insert] using And.intro p q.proper
  · intro f hf
    rcases mem_insert.mp hf with rfl|m
    · exact .inl j
    exact .inl ((q.large _ m).resolve_right (by omega))
  · intro f hf
    rcases mem_insert.mp hf with rfl|m
    · exact sub
    exact (q.inside _ m).trans sdiff_subset
  · intro x hx
    by_cases m : x ∈ e.members
    · exact ⟨e,mem_insert_self _ _,m⟩
    obtain ⟨f,h,y⟩ := q.cover x (mem_sdiff.mpr ⟨hx,m⟩)
    exact ⟨f,mem_insert_of_mem h,y⟩
  intro f hf g hg x u v
  rcases mem_insert.mp hf with rfl|m <;> rcases mem_insert.mp hg with rfl|l
  · rfl
  · exact (out _ l v u).elim
  · exact (out _ m u v).elim
  exact q.separate _ m _ l _ u v

end Partition

theorem partition_exists (A : Finset α) : ∃ B, Partition A B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
  rcases eq_empty_or_nonempty A with rfl|⟨a,ha⟩
  · exact ⟨∅,by constructor <;> simp⟩
  rcases eq_empty_or_nonempty (A.erase a) with x|⟨b,hb⟩
  · have e : A = (⟨a,a,a⟩ : Block α).members := by
      rw [←insert_erase ha,x]; simp [Block.members]
    rw [e]
    exact ⟨_,Partition.singleton (.inl rfl)⟩
  obtain ⟨ne,hb'⟩ := mem_erase.mp hb
  let e : Block α := ⟨a,a,b⟩
  have proper : e.Proper := .inl rfl
  have j : e.Joint := ne.symm
  have sub : e.members ⊆ A := insert_subset ha (insert_subset ha (singleton_subset_iff.mpr hb'))
  rcases eq_empty_or_nonempty (A \ e.members) with x|⟨c,hc⟩
  · rw [Subset.antisymm (sdiff_eq_empty_iff_subset.mp x) sub]
    exact ⟨_,Partition.singleton proper⟩
  by_cases size : 2 ≤ #(A \ e.members)
  · have small : A \ e.members ⊂ A :=
      ⟨sdiff_subset,fun q ↦ (mem_sdiff.mp (q ha)).2 (Block.has.mpr (.inl rfl))⟩
    obtain ⟨B,q⟩ := ih _ small
    exact ⟨_,Partition.extend proper j sub size q⟩
  obtain ⟨inA,out⟩ := mem_sdiff.mp hc
  have u : c ≠ a := fun eq ↦ out (Block.has.mpr (.inl eq))
  have v : c ≠ b := fun eq ↦ out (Block.has.mpr (.inr (.inr eq)))
  let f : Block α := ⟨a,b,c⟩
  have p : f.Proper := .inr ⟨u.symm,v.symm⟩
  have eq : A = f.members := by
    apply Subset.antisymm _ (insert_subset ha (insert_subset hb' (singleton_subset_iff.mpr inA)))
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_cases m : x ∈ e.members
    · simp [Block.members,e] at m
      exact m.imp_right Or.inl
    have xc := card_le_one.mp (show #(A \ e.members) ≤ 1 by omega)
      _ (mem_sdiff.mpr ⟨hx,m⟩) _ hc
    exact .inr (.inr xc)
  rw [eq]
  exact ⟨_,Partition.singleton p⟩

def partition (A : Finset α) := (partition_exists A).choose
theorem partitions (A : Finset α) : Partition A (partition A) := (partition_exists A).choose_spec

end
end VectorSharing
