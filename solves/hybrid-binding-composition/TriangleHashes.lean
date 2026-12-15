import EventCuts

/-
  Explicit instantiation of the triangle event cover with three hash primitives.
  Equal outputs at all three edges are conditioned on; a changed endpoint
  yields an actual collision of that edge's hash. Each primitive contributes
  one event even when both of its endpoints change.
-/

namespace HybridKEM

universe u v w x y z

abbrev HashCollision {A : Type u} {B : Type v} (h : A → B) (a a' : A) : Prop :=
  a ≠ a' ∧ h a = h a'

def hashTrianglePattern
    {A : Type u} {B : Type v} {C : Type w}
    {H12 : Type x} {H23 : Type y} {H13 : Type z}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq H12] [DecidableEq H23] [DecidableEq H13]
    (h12 : A × B → H12) (h23 : B × C → H23) (h13 : A × C → H13)
    (a a' : A) (b b' : B) (c c' : C) : TrianglePattern where
  same1 := decide (a = a')
  same2 := decide (b = b')
  same3 := decide (c = c')
  fail12 := decide (HashCollision h12 (a, b) (a', b'))
  fail23 := decide (HashCollision h23 (b, c) (b', c'))
  fail13 := decide (HashCollision h13 (a, c) (a', c'))

theorem hashes_induce_admissible_triangle
    {A : Type u} {B : Type v} {C : Type w}
    {H12 : Type x} {H23 : Type y} {H13 : Type z}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq H12] [DecidableEq H23] [DecidableEq H13]
    (h12 : A × B → H12) (h23 : B × C → H23) (h13 : A × C → H13)
    (a a' : A) (b b' : B) (c c' : C)
    (hout12 : h12 (a, b) = h12 (a', b'))
    (hout23 : h23 (b, c) = h23 (b', c'))
    (hout13 : h13 (a, c) = h13 (a', c')) :
    TriangleAdmissible (hashTrianglePattern h12 h23 h13 a a' b b' c c') := by
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp_all [TriangleAdmissible, hashTrianglePattern, HashCollision]

/-- Pointwise multi-collision cover for the actual three hash functions. -/
theorem hash_triangle_collision_bound
    {A : Type u} {B : Type v} {C : Type w}
    {H12 : Type x} {H23 : Type y} {H13 : Type z}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq H12] [DecidableEq H23] [DecidableEq H13]
    (h12 : A × B → H12) (h23 : B × C → H23) (h13 : A × C → H13)
    (a a' : A) (b b' : B) (c c' : C)
    (hout12 : h12 (a, b) = h12 (a', b'))
    (hout23 : h23 (b, c) = h23 (b', c'))
    (hout13 : h13 (a, c) = h13 (a', c')) :
    2 * indicator (!(decide (a = a') && decide (b = b') && decide (c = c'))) ≤
      indicator (decide (HashCollision h12 (a, b) (a', b'))) +
      indicator (decide (HashCollision h23 (b, c) (b', c'))) +
      indicator (decide (HashCollision h13 (a, c) (a', c'))) := by
  exact triangle_two_failures
    (hashTrianglePattern h12 h23 h13 a a' b b' c c')
    (hashes_induce_admissible_triangle h12 h23 h13 a a' b b' c c'
      hout12 hout23 hout13)

/-- Three equality patterns showing that the coefficient 1/2 is exact at the
    level of event constraints. This is not a PPT reduction lower bound. -/
def triangleTightPatterns : List TrianglePattern :=
  [⟨false, true, true, true, false, true⟩,
   ⟨true, false, true, true, true, false⟩,
   ⟨true, true, false, false, true, true⟩]

theorem triangle_tight_patterns_admissible :
    ∀ p ∈ triangleTightPatterns, TriangleAdmissible p := by
  intro p hp
  simp [triangleTightPatterns] at hp
  rcases hp with h | h | h <;> subst p <;> simp [TriangleAdmissible]

theorem triangle_half_coefficient_attained :
    mass triangleTightPatterns (fun _ => 1) triangleBad = 3 ∧
    mass triangleTightPatterns (fun _ => 1) (fun p => p.fail12) = 2 ∧
    mass triangleTightPatterns (fun _ => 1) (fun p => p.fail23) = 2 ∧
    mass triangleTightPatterns (fun _ => 1) (fun p => p.fail13) = 2 := by decide

#print axioms hashes_induce_admissible_triangle
#print axioms hash_triangle_collision_bound
#print axioms triangle_half_coefficient_attained

end HybridKEM
