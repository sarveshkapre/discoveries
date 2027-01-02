import Sharing.Vector.Dates

/-! # Two coordinates and three one-dimensional projections

A common output carries both coordinates. In a triple, each pair of
groups gets a different projection. Any two determine the vector, even
in characteristic two.
-/
namespace VectorSharing
open Finset
noncomputable section
open scoped Classical

inductive Channel
| both | ab | ac | bc
deriving DecidableEq

instance : Fintype Channel :=
  ⟨{.both,.ab,.ac,.bc},by intro i; cases i <;> simp⟩

abbrev Vec (F : Type) := F × F

namespace Channel
variable {F : Type} [Field F] {c k : Channel}
def project (c : Channel) : Vec F →ₗ[F] Vec F :=
  match c with
  | both => LinearMap.id
  | ab => (LinearMap.fst F F F).prod 0
  | ac => (LinearMap.snd F F F).prod 0
  | bc => (LinearMap.fst F F F + LinearMap.snd F F F).prod 0

@[simp] theorem project_both (z : Vec F) : both.project z = z := rfl
@[simp] theorem project_ab (z : Vec F) : ab.project z = (z.1,0) := rfl
@[simp] theorem project_ac (z : Vec F) : ac.project z = (z.2,0) := rfl
@[simp] theorem project_bc (z : Vec F) : bc.project z = (z.1 + z.2,0) := rfl

theorem identify (ne : c ≠ k) {z t : Vec F}
    (h : c.project z = c.project t) (l : k.project z = k.project t) : z = t := by
  rcases z with ⟨x,y⟩
  rcases t with ⟨a,b⟩
  cases c <;> cases k <;> simp_all

/-- The two annihilators cannot contain opposite nonzero weights. -/
theorem independent (nc : c ≠ both) (nk : k ≠ both) (ne : c ≠ k)
    (w z : Vec F →ₗ[F] F) (l : ∀ x, c.project x = 0 → w x = 0)
    (r : ∀ x, k.project x = 0 → z x = 0) (eq : w + z = 0) : w = 0 := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have decomposition : ∃ a b : Vec F, c.project a = 0 ∧ k.project b = 0 ∧
      (x,y) = a + b := by
    cases c <;> cases k <;> try contradiction
    · exact ⟨(0,y),(x,0),by simp⟩
    · exact ⟨(0,x+y),(x,-x),by simp⟩
    · exact ⟨(x,0),(0,y),by simp⟩
    · exact ⟨(x+y,0),(-y,y),by simp⟩
    · exact ⟨(x,-x),(0,y+x),by simp⟩
    · exact ⟨(-y,y),(x+y,0),by simp⟩
  obtain ⟨a,b,u,v,h⟩ := decomposition
  have wb : w b = 0 := by simpa [r b v] using LinearMap.congr_fun eq b
  rw [h,map_add,l a u,wb]
  simp

end Channel

variable {α : Type} [DecidableEq α]
namespace Block
def uses (e : Block α) (c : Channel) := if e.Triple then c ≠ .both else c = .both
def left (e : Block α) (c : Channel) := if c = .bc then e.b else e.a
def right (e : Block α) (c : Channel) := if c = .ab then e.b else e.c

@[simp] theorem left_mem (e : Block α) (c : Channel) : e.left c ∈ e.members := by
  unfold left; split <;> simp
@[simp] theorem right_mem (e : Block α) (c : Channel) : e.right c ∈ e.members := by
  unfold right; split <;> simp

omit [DecidableEq α] in
theorem two {e : Block α} (p : e.Proper) (j : e.Joint) {c} (u : e.uses c) :
    e.left c ≠ e.right c := by
  cases c <;> simp [left,right] <;> try exact j
  · by_contra h
    simp [uses,Triple,h] at u
  · exact (p.resolve_left (by intro h; simp [uses,Triple,h] at u)).2

end Block
end
end VectorSharing
