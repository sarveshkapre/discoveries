import Sharing.Vector.Pairs
import Sharing.Vector.Duality

/-! # The projected equations for a private set

Every address visible to the set is fixed. In a singleton block we
keep the equation for a linked anchor even when its holder is missing.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}

open Extra (cross member crossing)
abbrev Cell (n : ℕ) := Edge n × ℕ
abbrev Row (n : ℕ) := Day n × Channel

def Active (T : Family n) (I : Edge n) (e : Day n) (c : Channel) :=
  Occurs T e ∧ e.uses c ∧ (time e ∈ I ∨ Links T (time e))

def hole (T : Family n) (I : Edge n) (e : Day n) (c : Channel) :=
  (pairs T e c).filter fun p ↦ ∀ u ∈ p, u ∉ I

def cell (T : Family n) (d : ℕ) (e : Day n) (p : Edge n) : Cell n := (p,slot T d p e)

def entries (T : Family n) (I : Edge n) (d : ℕ) (z : Row n) : Finset (Cell n) :=
  if Active T I z.1 z.2 then (hole T I z.1 z.2).image (cell T d z.1) else ∅

def sides (T : Family n) (I : Edge n) (e : Day n) (c : Channel) :=
  (L T e c ∩ R T e c) \ I

variable {F : Type} [Field F] {x y : Cell n}
def demand (T : Family n) (I : Edge n) (β : Vec F) (e : Day n) (c : Channel) :=
  if e.Joint then β - #(sides T I e c) • β else #(sides T I e c) • β - β

def target (T : Family n) (I : Edge n) (β : Vec F) (z : Row n) :=
  if Active T I z.1 z.2 then demand T I β z.1 z.2 else 0

abbrev Law (T : Family n) (I : Edge n) (d : ℕ) (F : Type) [Field F] :=
  Projected.Relation (entries T I d) (fun z ↦ Channel.project (F:=F) z.2)

theorem entry : x ∈ entries T I d (e,c) ↔
    Active T I e c ∧ x.1 ∈ hole T I e c ∧ x.2 = slot T d x.1 e := by
  by_cases a : Active T I e c
  · rcases x with ⟨p,r⟩
    simp [entries,a,cell,eq_comm]
  simp [entries,a]

theorem present (m : x ∈ entries T I d (e,c)) : e ∈ common T x.1 :=
  at_date (entry.mp m).1.1 (mem_filter.mp (entry.mp m).2.1).1

theorem in_hole : p ∈ hole T I e c ↔
    p ∈ cross (L T e c \ I) (R T e c \ I) ∧ Allowed T e c p := by
  rw [hole,mem_filter,pairs,mem_filter,Extra.remaining,mem_filter]
  tauto

theorem on_diagonal (q : ¬e.Joint) (a : Active T I e c) : L T e c = R T e c := by
  have one := Block.one a.1.proper q
  have m := e.left_mem c
  have t := e.right_mem c
  rw [one,mem_singleton] at m t
  rw [L,R,m,t]

theorem visible (no : ¬wins T I) (a : Active T I e c) (u : A ∈ e.members) :
    (side T e A \ I).Nonempty := by
  obtain ⟨h,l⟩ := a.1.part u
  unfold side
  split
  · exact sdiff_nonempty.mpr (fun k ↦ no ⟨A,h,k⟩)
  · next b =>
    obtain ⟨i,hi,m⟩ := missing no h (by rw [l]; exact a.2.2.resolve_right b)
    exact ⟨i,mem_sdiff.mpr ⟨hi,m⟩⟩

theorem shared_edge (u : i ∈ sides T I e c) (v : j ∈ sides T I e c) (ne : i ≠ j) :
    {i,j} ∈ hole T I e c := by
  obtain ⟨mi,ni⟩ := mem_sdiff.mp u
  obtain ⟨mj,nj⟩ := mem_sdiff.mp v
  exact mem_filter.mpr ⟨both mi mj ne,by simp [ni,nj]⟩

theorem one_common (no : ¬wins T I) (a : Active T I e c)
    (h : ¬(hole T I e c).Nonempty) : #(sides T I e c) = 1 := by
  have le : #(sides T I e c) ≤ 1 := by
    apply card_le_one.mpr
    intro i u j v
    by_contra ne
    exact h ⟨_,shared_edge u v ne⟩
  have pos : (sides T I e c).Nonempty := by
    by_contra empty
    obtain ⟨i,u⟩ := visible no a (e.left_mem c)
    obtain ⟨j,v⟩ := visible no a (e.right_mem c)
    have ne : i ≠ j := by
      rintro rfl
      exact empty ⟨_,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp v).1⟩,
        (mem_sdiff.mp u).2⟩⟩
    apply h
    refine ⟨_,in_hole.mpr ⟨member u v ne,fun _ ↦ .inr ?_⟩⟩
    apply disjoint_left.mpr
    intro k mk both
    apply empty
    refine ⟨_,mem_sdiff.mpr ⟨both,?_⟩⟩
    rcases mem_insert.mp mk with rfl|m
    · exact (mem_sdiff.mp u).2
    rw [mem_singleton.mp m]
    exact (mem_sdiff.mp v).2
  exact le_antisymm le (card_pos.mpr pos)

theorem empty_target (no : ¬wins T I) (β : Vec F) (z : Row n)
    (h : ¬(entries T I d z).Nonempty) : target T I β z = 0 := by
  rcases z with ⟨e,c⟩
  by_cases a : Active T I e c
  · have one := one_common no a (fun ⟨p,hp⟩ ↦ h ⟨cell T d e p,entry.mpr ⟨a,hp,rfl⟩⟩)
    simp [target,a,demand,one]
  simp [target,a]

end
end VectorSharing
