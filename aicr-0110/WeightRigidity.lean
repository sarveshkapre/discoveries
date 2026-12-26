module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

namespace CircleSharing

variable {G R : Type*} [Fintype G] [AddCommMonoid R]

open scoped BigOperators

noncomputable def fiberMass {V : Type*} (weight : G → R) (view : G → V) (v : V) : R :=
  by
    classical
    exact ∑ x ∈ Finset.univ.filter (fun x => view x = v), weight x

theorem fiberMass_apply_of_injective {V : Type*} (weight : G → R) (view : G → V)
    (injective : Function.Injective view) (x : G) :
    fiberMass weight view (view x) = weight x := by
  classical
  have fiber : Finset.univ.filter (fun y => view y = view x) = {x} := by
    ext y
    simp [injective.eq_iff]
  simp [fiberMass, fiber]

variable [AddGroup G]

def weightPeriods (weight : G → R) : AddSubgroup G where
  carrier := {z | ∀ x, weight (x + z) = weight x}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    change ∀ y, weight (y + a) = weight y at ha
    change ∀ y, weight (y + b) = weight y at hb
    change weight (x + (a + b)) = weight x
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    change ∀ y, weight (y + a) = weight y at ha
    simpa using (ha (x + -a)).symm

/-- Uniform secret and perfect view privacy give the displayed factorization.
    When the joint maps are injective and the periods from the views span the
    dealer group, every dealer point has the same mass. -/
theorem weights_constant_of_private_views {I S : Type*} {V : I → Type*}
    (weight : G → R) (secret : G → S) (view : ∀ i, G → V i) (uniformPart : R → R)
    (periods : Set G) (span : AddSubgroup.closure periods = ⊤)
    (viewsInjective : ∀ i, Function.Injective (fun x => (secret x, view i x)))
    (factorization : ∀ i x, fiberMass weight (fun y => (secret y, view i y))
      (secret x, view i x) = uniformPart (fiberMass weight (view i) (view i x)))
    (periodCovered : ∀ z ∈ periods, ∃ i, ∀ x, view i (x + z) = view i x) :
    ∀ x, weight x = weight 0 := by
  have factor (i : I) (x : G) : weight x = uniformPart (fiberMass weight (view i) (view i x)) :=
    (fiberMass_apply_of_injective weight _ (viewsInjective i) x).symm.trans (factorization i x)
  have subset : periods ⊆ weightPeriods weight := by
    intro z hz
    obtain ⟨i, hv⟩ := periodCovered z hz
    intro x
    rw [factor i (x + z), factor i x, hv x]
  have top : (⊤ : AddSubgroup G) ≤ weightPeriods weight :=
    span ▸ (AddSubgroup.closure_le (weightPeriods weight)).2 subset
  intro x
  have hx : x ∈ weightPeriods weight := top (by simp)
  simpa using hx 0

end CircleSharing
