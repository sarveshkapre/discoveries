import Sharing.Vector.Packets
import Sharing.General.Size

/-! # A saving proportional to the degree

The count includes all reserve slots, even unused ones. One more
ordinary line than twice the number of possible partners pays for
the fresh vector when the batch has d−1 groups.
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

theorem cover_count (T : Family n) (v : Fin n) :
    ∑ e ∈ batch T v, #e.members = #(back T v) := by
  have m := partitions (back T v)
  have cover : (batch T v).biUnion Block.members = back T v := by
    ext A
    exact mem_biUnion.trans ⟨fun ⟨e,h,u⟩ ↦ m.inside e h u,m.cover _⟩
  have dis : Set.PairwiseDisjoint (↑(batch T v) : Set (Day n)) Block.members := by
    intro e he f hf ne
    exact disjoint_left.mpr (fun {_} h g ↦ ne (m.separate _ he _ hf _ h g))
  rw [←card_biUnion dis,cover]

theorem outputs_count (T : Family n) (v : Fin n) :
    2 * #(batch T v) + #(triples T v) =
      #(back T v) + if #(back T v) = 1 then 1 else 0 := by
  have p := partitions (back T v)
  have eq : 2 * #(batch T v) + #(triples T v) =
      ∑ e ∈ batch T v, (2 + if e.Triple then 1 else 0) := by
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
    rfl
  rw [eq]
  by_cases h : #(back T v) = 1
  · rw [if_pos h]
    have small (e) (m : e ∈ batch T v) : ¬e.Triple ∧ ¬e.Joint := by
      have le := (card_le_card (p.inside _ m)).trans h.le
      rw [Block.sizes (p.proper _ m)] at le
      split at le
      · omega
      split at le
      · omega
      exact ⟨by assumption,by assumption⟩
    have cnt := cover_count T v
    have size (e) (m : e ∈ batch T v) : #e.members = 1 := by
      rw [Block.one (p.proper _ m) (small e m).2,card_singleton]
    rw [sum_congr rfl size,sum_const,smul_eq_mul,mul_one] at cnt
    have two (e) (m : e ∈ batch T v) : (2 + if e.Triple then 1 else 0) = 2 := by
      simp [(small e m).1]
    rw [sum_congr rfl two,sum_const,smul_eq_mul,cnt,h]
  rw [if_neg h,add_zero,←cover_count]
  apply sum_congr rfl
  intro e he
  rw [Block.sizes (p.proper _ he),if_pos ((p.large _ he).resolve_right h)]
  split <;> rfl

theorem width {h : ℕ} (g : Valid T d) (hd : 2 ≤ d) (wh : 2*(n-2)+1 ≤ h) (v : Fin n) :
    #(Ordinary.positions T v d h) + 2*#(places T v d) + #(triples T v) + d ≤ d*(2*h+2) := by
  have k := g.split v
  have coeff :
      ((if #(back T v) = 0 then 1 else 0) + (d-#(back T v)) + 2*#(back T v)) +
       count T d v ≤ d*2 := by
    unfold count
    split <;> omega
  have a := Nat.mul_le_mul_right h coeff
  rw [Nat.add_mul,mul_assoc] at a
  have tabs := Nat.mul_le_mul_left (count T d v)
    (show 2*#(partners v)+1 ≤ h by have := Extra.partners_bound v; omega)
  rw [Nat.mul_add,Nat.mul_one,mul_left_comm (count T d v)] at tabs
  have x : #((if Own T v d then {()} else ∅) : Finset Unit) = if Own T v d then 1 else 0 := by
    split <;> simp
  have cap : 2*(if Own T v d then 1 else 0) + 2*#(batch T v) + #(triples T v) ≤
      d + count T d v := by
    have := outputs_count T v
    unfold count
    by_cases own : Own T v d
    · have b := own.1
      have ne : #(back T v) ≠ 1 := fun h ↦ own.2.1 ⟨h,own.2.2⟩
      rw [if_neg ne] at this
      rw [if_pos own]; omega
    rw [if_neg own]
    split at this <;> omega
  rw [Extra.ordinary_size,places,card_disjSum,card_disjSum,card_product,card_range,x,Nat.mul_add d]
  omega

end
end VectorSharing
