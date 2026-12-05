import UniformTypes

/-! Relate the combinatorial number of colliding pairs to the Shannon entropy
of a hashed observation under the uniform distribution on candidate rows. -/
namespace CsirmazAudit

open Real

theorem uniformCollision_eq {T V : Type} [Fintype T] [Nonempty T] [Fintype V] [DecidableEq V]
    (view : T → V) :
    ∑ v, (margin view (uniformLaw T).prob v)^2 =
      collisionPairs view / (Fintype.card T : ℝ)^2 := by
  classical
  let mark (x : T) (v : V) : ℝ := if view x = v then 1 else 0
  have one (x y : T) : (∑ v, mark x v * mark y v) = if view x = view y then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (view y)]
    · simp [mark]
    · intro v _ diff
      simp [mark, diff.symm]
    · simp
  let n : ℝ := Fintype.card T
  have margin_eq (v : V) : margin view (uniformLaw T).prob v = (∑ x, mark x v) / n := by
    unfold margin
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : view x = v <;> simp [mark, uniformLaw, n, h]
  simp only [margin_eq, div_pow, ← Finset.sum_div]
  congr 1
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  unfold collisionPairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  exact one x y

theorem entropy_from_uniform_collisions {T V : Type} [Fintype T] [Nonempty T] [Fintype V]
    [DecidableEq V] (view : T → V) :
    -log (collisionPairs view / (Fintype.card T : ℝ)^2) ≤
      entropy (margin view (uniformLaw T).prob) := by
  rw [← uniformCollision_eq]
  exact entropy_ge_neg_log_collision (pushLaw view (uniformLaw T))

#print axioms entropy_from_uniform_collisions
end CsirmazAudit
