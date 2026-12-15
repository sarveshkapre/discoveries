import Std

/-
  Finite counting form of weighted bad-event cover bounds.

  This file formalizes deterministic implication and exact natural-number
  counting. Natural multiplicities encode every finite rational probability
  distribution after a common denominator is chosen. Normalization and
  cryptographic game reductions are deliberately outside its scope.
-/

namespace HybridKEM

universe u v

/-- Sum a natural-valued function over a list, retaining multiplicities. -/
def total {Ω : Type u} : List Ω → (Ω → Nat) → Nat
  | [], _ => 0
  | ω :: rest, f => f ω + total rest f

@[simp] theorem total_nil {Ω : Type u} (f : Ω → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons {Ω : Type u} (ω : Ω) (rest : List Ω) (f : Ω → Nat) :
    total (ω :: rest) f = f ω + total rest f := rfl

theorem total_ext {Ω : Type u} (samples : List Ω) (f g : Ω → Nat)
    (h : ∀ ω ∈ samples, f ω = g ω) : total samples f = total samples g := by
  induction samples with
  | nil => rfl
  | cons ω rest ih =>
      have hω := h ω (by simp)
      have hr : ∀ v ∈ rest, f v = g v := by
        intro v hv
        exact h v (by simp [hv])
      simp only [total_cons, hω, ih hr]

theorem total_mono {Ω : Type u} (samples : List Ω) (f g : Ω → Nat)
    (h : ∀ ω ∈ samples, f ω ≤ g ω) : total samples f ≤ total samples g := by
  induction samples with
  | nil => exact Nat.le_refl 0
  | cons ω rest ih =>
      have hω := h ω (by simp)
      have hr : ∀ v ∈ rest, f v ≤ g v := by
        intro v hv
        exact h v (by simp [hv])
      exact Nat.add_le_add hω (ih hr)

theorem total_add {Ω : Type u} (samples : List Ω) (f g : Ω → Nat) :
    total samples (fun ω => f ω + g ω) = total samples f + total samples g := by
  induction samples with
  | nil => rfl
  | cons ω rest ih =>
      simp only [total_cons, ih]
      omega

theorem total_mul {Ω : Type u} (samples : List Ω) (c : Nat) (f : Ω → Nat) :
    total samples (fun ω => c * f ω) = c * total samples f := by
  induction samples with
  | nil => simp [total]
  | cons ω rest ih => simp [total, ih, Nat.mul_add]

theorem total_mul_right {Ω : Type u} (samples : List Ω) (c : Nat) (f : Ω → Nat) :
    total samples (fun ω => f ω * c) = total samples f * c := by
  induction samples with
  | nil => simp [total]
  | cons ω rest ih => simp [total, ih, Nat.add_mul]

theorem total_comm {Ω : Type u} {I : Type v}
    (samples : List Ω) (rules : List I) (f : Ω → I → Nat) :
    total samples (fun ω => total rules (f ω)) =
      total rules (fun r => total samples (fun ω => f ω r)) := by
  induction samples with
  | nil =>
      induction rules with
      | nil => rfl
      | cons r rest ih => simpa [total] using ih
  | cons ω rest ih =>
      simp only [total_cons, ih]
      rw [← total_add]

/-- Boolean event indicator with value zero or one. -/
def indicator (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem indicator_false : indicator false = 0 := rfl
@[simp] theorem indicator_true : indicator true = 1 := rfl

/-- Unnormalized exact event mass under arbitrary natural multiplicities. -/
def mass {Ω : Type u} (samples : List Ω) (multiplicity : Ω → Nat)
    (event : Ω → Bool) : Nat :=
  total samples (fun ω => multiplicity ω * indicator (event ω))

/--
  Weighted cover theorem, with all rational weights cleared to natural numbers.

  If each bad outcome is covered to depth `denominator` by local violation
  events with weights `weight`, then the weighted local masses bound
  `denominator` times the global bad mass. No independence is assumed.
-/
theorem weighted_event_cover {Ω : Type u} {I : Type v}
    (samples : List Ω) (rules : List I)
    (multiplicity : Ω → Nat) (bad : Ω → Bool)
    (violation : I → Ω → Bool) (weight : I → Nat) (denominator : Nat)
    (hcover : ∀ ω ∈ samples,
      denominator * indicator (bad ω) ≤
        total rules (fun r => weight r * indicator (violation r ω))) :
    denominator * mass samples multiplicity bad ≤
      total rules (fun r => weight r * mass samples multiplicity (violation r)) := by
  calc
    denominator * mass samples multiplicity bad =
        total samples (fun ω =>
          multiplicity ω * (denominator * indicator (bad ω))) := by
      unfold mass
      rw [← total_mul]
      apply total_ext
      intro ω hω
      exact Nat.mul_left_comm _ _ _
    _ ≤ total samples (fun ω =>
          multiplicity ω * total rules
            (fun r => weight r * indicator (violation r ω))) := by
      apply total_mono
      intro ω hω
      exact Nat.mul_le_mul_left (multiplicity ω) (hcover ω hω)
    _ = total samples (fun ω => total rules
          (fun r => multiplicity ω * (weight r * indicator (violation r ω)))) := by
      apply total_ext
      intro ω hω
      exact (total_mul rules (multiplicity ω) _).symm
    _ = total rules (fun r => total samples
          (fun ω => multiplicity ω * (weight r * indicator (violation r ω)))) :=
      total_comm samples rules _
    _ = total rules (fun r => weight r * mass samples multiplicity (violation r)) := by
      apply total_ext
      intro r hr
      unfold mass
      rw [← total_mul]
      apply total_ext
      intro ω hω
      exact Nat.mul_left_comm _ _ _

/-- A threshold cover is the special case where every local weight is one. -/
theorem threshold_event_cover {Ω : Type u} {I : Type v}
    (samples : List Ω) (rules : List I)
    (multiplicity : Ω → Nat) (bad : Ω → Bool)
    (violation : I → Ω → Bool) (threshold : Nat)
    (hcover : ∀ ω ∈ samples,
      threshold * indicator (bad ω) ≤
        total rules (fun r => indicator (violation r ω))) :
    threshold * mass samples multiplicity bad ≤
      total rules (fun r => mass samples multiplicity (violation r)) := by
  have h := weighted_event_cover samples rules multiplicity bad violation
    (fun _ => 1) threshold (by simpa using hcover)
  simpa using h

/-- The three target coordinates in the triangle example. -/
inductive Vertex3 where
  | v1 | v2 | v3
  deriving DecidableEq, Repr

/-- Each edge names one primitive, so one primitive is counted only once. -/
inductive Edge3 where
  | e12 | e23 | e13
  deriving DecidableEq, Repr

/-- Record of coordinate equality and grouped primitive-collision events. -/
structure TrianglePattern where
  same1 : Bool
  same2 : Bool
  same3 : Bool
  fail12 : Bool
  fail23 : Bool
  fail13 : Bool
  deriving DecidableEq, Repr

/-- All edge-output equalities are conditioned on; changing an edge input
    forces failure of that edge primitive. -/
def TriangleAdmissible (p : TrianglePattern) : Prop :=
  ((p.same1 = false ∨ p.same2 = false) → p.fail12 = true) ∧
  ((p.same2 = false ∨ p.same3 = false) → p.fail23 = true) ∧
  ((p.same1 = false ∨ p.same3 = false) → p.fail13 = true)

def triangleBad (p : TrianglePattern) : Bool :=
  !(p.same1 && p.same2 && p.same3)

def triangleViolation (e : Edge3) (p : TrianglePattern) : Bool :=
  match e with
  | .e12 => p.fail12
  | .e23 => p.fail23
  | .e13 => p.fail13

/-- Pointwise: a changed target forces at least two distinct primitive failures. -/
theorem triangle_two_failures (p : TrianglePattern)
    (hp : TriangleAdmissible p) :
    2 * indicator (triangleBad p) ≤
      indicator p.fail12 + indicator p.fail23 + indicator p.fail13 := by
  obtain ⟨s1, s2, s3, f12, f23, f13⟩ := p
  cases s1 <;> cases s2 <;> cases s3 <;>
    cases f12 <;> cases f23 <;> cases f13 <;>
    simp_all [TriangleAdmissible, triangleBad, indicator]

/-- Exact finite-distribution triangle bound; no independence is required. -/
theorem triangle_count_bound {Ω : Type u}
    (samples : List Ω) (multiplicity : Ω → Nat) (pattern : Ω → TrianglePattern)
    (hadmissible : ∀ ω ∈ samples, TriangleAdmissible (pattern ω)) :
    2 * mass samples multiplicity (fun ω => triangleBad (pattern ω)) ≤
      mass samples multiplicity (fun ω => (pattern ω).fail12) +
      mass samples multiplicity (fun ω => (pattern ω).fail23) +
      mass samples multiplicity (fun ω => (pattern ω).fail13) := by
  have h := threshold_event_cover samples
    [Edge3.e12, Edge3.e23, Edge3.e13] multiplicity
    (fun ω => triangleBad (pattern ω))
    (fun e ω => triangleViolation e (pattern ω)) 2 (by
      intro ω hω
      simpa [total, triangleViolation, Nat.add_assoc] using
        triangle_two_failures (pattern ω) (hadmissible ω hω))
  simpa [total, triangleViolation, Nat.add_assoc] using h

#print axioms weighted_event_cover
#print axioms threshold_event_cover
#print axioms triangle_two_failures
#print axioms triangle_count_bound

end HybridKEM
