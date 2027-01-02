import Sharing.Three.ReadRows

/-! # One crossing term may use the opening equation
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {s : ExtraKey F} {r : Tape F n}

theorem cross_read (t : Sink T v) (m : e ∈ back T v) (sub : e ⊆ I)
    (l : i ∈ left T v) (k : j ∈ right T v) : i ∈ I ∨ j ∈ I := by
  rcases either t m with rfl|rfl
  · exact Or.inl (sub (in_prev.mp l).1)
  rw [right,if_pos t] at k
  exact Or.inr (sub (in_prev.mp k).1)

namespace Silent
variable (a : Silent z T s r I)
include a

theorem read_cross (h : Shape T) (t : Sink T v) (m : e ∈ back T v) (sub : e ⊆ I)
    (hp : p ∈ outside T v) (u : ¬ FirstPair T p) : mask r p = 0 := by
  obtain ⟨i,l,j,k,ne,rfl⟩ := Extra.crossing.mp hp
  have x := sink_initial h t (left_lt t l)
  have y := sink_initial h t (right_lt t k)
  rcases cross_read t m sub l k with q|q
  · exact a.mask_zero h q x y ne u
  rw [Finset.pair_comm] at u ⊢
  exact a.mask_zero h q y x ne.symm u

theorem read_bridge (h : Shape T) (t : Sink T v) (m : e ∈ back T v) (sub : e ⊆ I)
    (hp : p ∈ outside T v) (u : FirstPair T p) :
    (core z T s r (source T v p)).1 = 0 ∨ (core z T s r (source T v p)).1 = s.1 := by
  obtain ⟨l,k,ne,eq⟩ := addressed hp
  rcases cross_read t m sub l k with q|q
  · left
    exact congrArg Prod.fst (a.core_zero q (fun b ↦ at_two b (sink_initial h t (left_lt t l))))
  right
  rw [eq] at u
  have c := primary_sum (z:=z) (s:=s) (r:=r) h u ne
  rwa [a.core_zero q (fun b ↦ at_two b (sink_initial h t (right_lt t k))),
    Prod.fst_zero,add_zero] at c

theorem read_dues (h : Shape T) (t : Sink T v) (m : e ∈ back T v) (sub : e ⊆ I) :
    dues z T s r v = 0 ∨ dues z T s r v = -s.1 := by
  unfold dues
  by_cases o : ∃ p ∈ outside T v, FirstPair T p
  · obtain ⟨p,hp,u⟩ := o
    have c : ∑ r' ∈ (outside T v).erase p, mask r r' = 0 := by
      apply sum_eq_zero
      intro j b
      obtain ⟨q,d⟩ := mem_erase.mp b
      exact a.read_cross h t m sub d (fun f ↦ q (f.1.unique u.1))
    rw [source_sum u hp,c,add_zero]
    rcases a.read_bridge h t m sub hp u with z|z <;> simp [z]
  left
  apply sum_eq_zero
  intro p hp
  have u : ¬FirstPair T p := fun x ↦ o ⟨p,hp,x⟩
  rw [fee,if_neg u]
  exact a.read_cross h t m sub hp u

theorem recover (h : Shape T) (odd : (2:F) ≠ 0) (he : e ∈ T) (sub : e ⊆ I) : s = 0 := by
  by_cases t : Sink T (last e)
  case neg => exact a.single_zero h ⟨he,t⟩ sub
  refine Prod.ext ?_ (a.plane_recovery h t (back_mem he) sub)
  have b := congrArg Prod.fst (a.main_zero (sub (h.1.mem he)))
  simp only [packet,if_pos t,Prod.fst_zero,sub_eq_zero] at b
  change s.1 = 0
  rcases a.read_dues h t (back_mem he) sub with w|w
  · exact b.trans w
  have c : (2:F) * s.1 = 0 := by rw [two_mul,←sub_neg_eq_add,←w,sub_eq_zero]; exact b
  exact (mul_eq_zero.mp c).resolve_left odd

end Silent

end
end Three
