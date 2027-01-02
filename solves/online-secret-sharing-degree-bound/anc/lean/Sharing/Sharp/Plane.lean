import Sharing.Sharp.Dates
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Two coordinates, two projections

A projection drops exactly one direction. The two directions at a
double completion are different from all participant labels.
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

abbrev Plane (F : Type) := F × F

def ray (t : F) : Plane F := (1,t)
def up (F : Type) [Field F] : Plane F := (0,1)
def along (c : F) (x : Plane F) : F := x.2 - c*x.1

def screen (c : F) : Plane F →ₗ[F] Plane F where
  toFun x := (0,along c x)
  map_add' x y := by simp [along,mul_add]; ring
  map_smul' d x := by simp [along]; ring

@[simp] theorem blind (c : F) : screen c (ray c) = 0 := by
  ext <;> simp [screen,along,ray]

theorem vertical {w : Plane F →ₗ[F] F} {c : F} (h : w (ray c) = 0)
    (k : w (up F) = 0) : w = 0 := by
  apply LinearMap.ext
  intro x
  have a : x = x.1 • ray c + (x.2 - x.1*c) • up F := by ext <;> simp [ray,up]
  conv_lhs => rw [a,map_add,map_smul,map_smul,h,k]
  simp

theorem difference {w : Plane F →ₗ[F] F} {c d : F}
    (h : w (ray c) = 0) (k : w (ray d) = 0) (nw : w ≠ 0) : c = d := by
  by_contra ne
  have e : ray c - ray d = (c-d) • up F := by ext <;> simp [ray,up]
  have t := congrArg w e
  rw [map_sub,h,k,sub_zero,map_smul,eq_comm,smul_eq_mul,mul_eq_zero] at t
  have u := t.resolve_left (sub_ne_zero.mpr ne)
  exact nw (vertical h u)

structure Labels (z : Fin n → F) : Prop where
  distinct : Function.Injective z
  zero : ∀ i, z i ≠ 0
  one : ∀ i, z i ≠ 1

theorem Labels.avoids {z : Fin n → F} (a : Labels z) (T : Family n) (i : Fin n) (e : Edge n) :
    z i ≠ slope T e F := by
  unfold slope
  split
  · exact a.zero i
  · exact a.one i

theorem directions (h : Valid T 2) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (time : last e = last f) : slope T e F ≠ slope T f F := by
  have u := double h he hf ne time
  have a := either u (back_mem he)
  have b := either u (in_back.mpr ⟨hf,time.symm⟩)
  unfold slope
  rw [←time]
  split <;> split <;> first | exact zero_ne_one | exact one_ne_zero | grind

/-- A zero operator ignores a row. The identity enforces both coordinates. -/
def observe (T : Family n) (I e : Edge n) (F : Type) [Field F] : Plane F →ₗ[F] Plane F :=
  if Active T I e then
    if Thin T (last e) then screen (slope T e F) else LinearMap.id
  else 0

end
end Incidence
