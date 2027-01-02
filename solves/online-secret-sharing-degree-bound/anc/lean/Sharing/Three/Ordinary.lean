import Sharing.Three.Dealer

/-! # Each ordinary group satisfies a three-coordinate equation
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

theorem from_back (h : Shape T) (m : Single T e) : first T (last e) = e := by
  have c : first T (last e) ∈ back T (last e) := selected ⟨_,back_mem m.1⟩
  exact Classical.byContradiction fun ne ↦ m.2 (double h.1 m.1 (in_back.mp c).1 (Ne.symm ne) (advancing c).symm)

theorem final_give (m : Ordinary T e) :
    give z T s r e (last e) = core z T s r (last e) := by
  have x : ¬old T (last e) e := fun b ↦ lt_irrefl _ (old_person b)
  simp [give,entry,rate,vector,solo,inclined,x,scale_one m]

theorem ordinary_sum (h : Shape T) (m : Single T e) :
    (∑ i ∈ e, give z T s r e i) + inside T r e = s := by
  rw [←add_sum_erase _ _ (h.1.mem m.1),final_give m.2,
    balance (show building T (last e) from ⟨⟨e,back_mem m.1⟩,m.2⟩),from_back h m]
  unfold prev
  abel

theorem primary_sum (h : Shape T) (m : FirstPair T {i,j}) (ne : i ≠ j) :
    (core z T s r i).1 + (core z T s r j).1 = s.1 := by
  have b : ¬ FirstTriple T {i,j} := fun t ↦ by have w := t.2; rw [m.2] at w; contradiction
  have t := congrArg Prod.fst (ordinary_sum (z:=z) (r:=r) (s:=s) h ⟨m.1.1,m.1.solo⟩)
  simpa [ne,inside,inner,b,give,entry,rate,solo,never_old m.1] using t

end
end Three
