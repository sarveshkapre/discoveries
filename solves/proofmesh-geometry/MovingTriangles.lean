import Mathlib

/- Adapted from the ProofMesh geometry engine.
Copyright (c) 2026 ProofMesh contributors. See ProofMesh-license.txt. -/

/-! Coordinates use a single positive denominator per mesh. The integer numerator
representation is exact for evaluated binary coordinates and their affine images. -/
namespace ProofMesh

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

inductive Axis | x | y | z deriving DecidableEq, Repr, Inhabited

def V3.coord (p : V3) : Axis → Int
  | .x => p.x | .y => p.y | .z => p.z

structure Face where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr, Inhabited

structure Mesh where
  denominator : Nat
  vertices : Array V3
  faces : List Face
  deriving DecidableEq, Repr

def Face.ids (f : Face) := [f.a, f.b, f.c]

def Mesh.point (m : Mesh) (i : Nat) : V3 := m.vertices[i]?.getD default

namespace Spec
abbrev ValidIndices (m : Mesh) : Prop :=
  ∀ f ∈ m.faces, ∀ i ∈ f.ids, i < m.vertices.size

/-- Nonzero cross product of the displacement vectors; precisely affine rank two. -/
def independent (p q r : V3) : Prop :=
  (q.y-p.y)*(r.z-p.z) ≠ (q.z-p.z)*(r.y-p.y) ∨
  (q.z-p.z)*(r.x-p.x) ≠ (q.x-p.x)*(r.z-p.z) ∨
  (q.x-p.x)*(r.y-p.y) ≠ (q.y-p.y)*(r.x-p.x)

instance (p q r : V3) : Decidable (independent p q r) := by
  unfold independent
  infer_instance

abbrev Nondegenerate (m : Mesh) : Prop :=
  ∀ f ∈ m.faces, independent (m.point f.a) (m.point f.b) (m.point f.c)

end Spec
end ProofMesh

namespace ProofMesh
namespace Spec

/-- Real barycentric coordinates quantify over the entire triangle, including its boundary. -/
structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ

abbrev Weights.InSimplex (w : Weights) :=
  0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ w.a + w.b + w.c = 1

def mix (w : Weights) (x y z : ℝ) := w.a*x + w.b*y + w.c*z

def location (m : Mesh) (f : Face) (w : Weights) (k : Axis) : ℝ :=
  mix w ((m.point f.a).coord k) ((m.point f.b).coord k) ((m.point f.c).coord k)

end Spec
end ProofMesh

namespace ProofMesh.Spec

structure Shift where
  x : Rat
  y : Rat
  z : Rat
  deriving Repr

def Shift.component (d : Shift) : Axis → Rat
  | .x => d.x | .y => d.y | .z => d.z

structure Sweep where
  moving : Mesh
  fixed : Mesh
  travel : Shift
  tolerance : Rat

/-- Surface proximity within a Cartesian tolerance cube, in world units.
At zero tolerance this is boundary contact. The moving part translates uniformly
through the entire closed interval; the fixed part is stationary. -/
def CloseDuring (q : Sweep) (a b : Face) : Prop :=
  ∃ (u v : Weights) (t : ℝ), u.InSimplex ∧ v.InSimplex ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ k, |location q.moving a u k / q.moving.denominator + t * q.travel.component k -
          location q.fixed b v k / q.fixed.denominator| ≤ (q.tolerance : ℝ)

/-- A contact at the particular travel fraction given in the certificate. -/
def ContactAt (q : Sweep) (a b : Face) (t : ℝ) : Prop :=
  ∃ u v : Weights, u.InSimplex ∧ v.InSimplex ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ k, |location q.moving a u k / q.moving.denominator + t * q.travel.component k -
          location q.fixed b v k / q.fixed.denominator| ≤ (q.tolerance : ℝ)

abbrev SweepClear (q : Sweep) :=
  ∀ a ∈ q.moving.faces, ∀ b ∈ q.fixed.faces, ¬ CloseDuring q a b

end ProofMesh.Spec

namespace ProofMesh

/-- Valid triangle indices make the fallback branch unreachable. -/
theorem point_at_index (m : Mesh) (i : Nat) (hi : i < m.vertices.size) :
    m.point i = m.vertices[i] := by
  simp [Mesh.point, hi]

end ProofMesh

#print axioms ProofMesh.point_at_index
