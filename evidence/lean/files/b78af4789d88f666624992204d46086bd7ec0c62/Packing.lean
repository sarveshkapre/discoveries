import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace DotProductPacking

open Finset
open scoped BigOperators

variable {F : Type*} [Field F]

def pack (slope : F) (answer : F × F) : F :=
  answer.1 + slope * answer.2

theorem collision_unique {x y : F × F} (hne : x ≠ y) {a b : F}
    (ha : pack a x = pack a y) (hb : pack b x = pack b y) : a = b := by
  have hsecond : x.2 ≠ y.2 := by
    intro h
    have hfirst : x.1 = y.1 := by
      apply add_right_cancel (b := a * y.2)
      simpa [pack, h] using ha
    exact hne (Prod.ext hfirst h)
  have hprod : (a - b) * (x.2 - y.2) = 0 := by
    unfold pack at ha hb
    linear_combination ha - hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hsecond))

section Finite

variable [Fintype F] [DecidableEq F]

private def hits (x y : F × F) : Finset F :=
  univ.filter fun a => x ≠ y ∧ pack a x = pack a y

def collisionSlopes (box : Finset (F × F)) (x : F × F) : Finset F :=
  box.biUnion (hits x)

theorem card_collisionSlopes_le (box : Finset (F × F)) (x : F × F) :
    (collisionSlopes box x).card ≤ box.card := by
  unfold collisionSlopes
  have hbound (y : F × F) (_ : y ∈ box) : (hits x y).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact collision_unique ha'.1 ha'.2 hb'.2
  simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul box (hits x) 1 hbound

/-- Any nonzero difference represented in the difference box contributes
at most one raw slope that can collapse two bounded answers. -/
theorem injective_of_avoids_differences (box diffs : Finset (F × F)) (a : F)
    (hcover : ∀ x ∈ box, ∀ y ∈ box, x ≠ y →
      (x.1 - y.1, x.2 - y.2) ∈ diffs)
    (ha : a ∉ collisionSlopes diffs (0, 0)) :
    ∀ x ∈ box, ∀ y ∈ box, pack a x = pack a y → x = y := by
  intro x hx y hy heq
  by_contra hne
  apply ha
  apply Finset.mem_biUnion.mpr
  refine ⟨(x.1 - y.1, x.2 - y.2), hcover x hx y hy hne, ?_⟩
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro h
    exact hne (Prod.ext (sub_eq_zero.mp (by simpa using congrArg Prod.fst h.symm))
      (sub_eq_zero.mp (by simpa using congrArg Prod.snd h.symm)))
  · simp only [pack, mul_zero, add_zero] at *
    linear_combination -heq

def repaired (bad : Finset F) (fallback slope : F) : F :=
  if slope ∈ bad then fallback else slope

def acceptingSlopes (accepts : Finset (F × F)) (x : F × F)
    (bad : Finset F) (fallback : F) : Finset F :=
  univ.filter fun a => ∃ y ∈ accepts, pack (repaired bad fallback a) x =
    pack (repaired bad fallback a) y

/-- For a fixed, rejected true answer, the raw slopes that turn it into an
accepted answer lie in the repair set or the union of single collisions. -/
theorem card_false_accepts_le (accepts : Finset (F × F)) (x : F × F)
    (hx : x ∉ accepts) (bad : Finset F) (fallback : F) :
    (acceptingSlopes accepts x bad fallback).card ≤ bad.card + accepts.card := by
  have hsub : acceptingSlopes accepts x bad fallback ⊆ bad ∪ collisionSlopes accepts x := by
    intro a ha
    by_cases hb : a ∈ bad
    · exact Finset.mem_union_left _ hb
    · obtain ⟨y, hy, heq⟩ := (Finset.mem_filter.mp ha).2
      apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨mem_univ _, fun h => hx (h ▸ hy), by simpa [repaired, hb] using heq⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left
      (card_collisionSlopes_le accepts x) _))

theorem honest_accepts (accepts : Finset (F × F)) (x : F × F)
    (hx : x ∈ accepts) (bad : Finset F) (fallback a : F) :
    a ∈ acceptingSlopes accepts x bad fallback :=
  Finset.mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩

end Finite

#print axioms card_false_accepts_le
#print axioms honest_accepts
#print axioms injective_of_avoids_differences

end DotProductPacking
