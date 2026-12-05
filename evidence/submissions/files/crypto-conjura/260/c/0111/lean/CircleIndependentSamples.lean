import CircleFiniteEntropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

namespace CircleFiniteProbability.Law

open scoped BigOperators
open Finset

variable {A I J X : Type*} [Fintype A] [Fintype I] [Fintype J] [Fintype X]

theorem map_equiv_weight [DecidableEq X] (p : Law A) (e : A ≃ X) (x : X) :
    (p.map e).weight x = p.weight (e.symm x) := by
  classical
  simp only [map, sum_filter, Equiv.apply_eq_iff_eq_symm_apply]
  simp

/-- The product law of a finite collection of independent identically
distributed samples. -/
def independent (p : Law A) (I : Type*) [Fintype I] [DecidableEq I] : Law (I → A) where
  weight x := ∏ i, p.weight (x i)
  nonneg x := prod_nonneg (fun i _ => p.nonneg (x i))
  total := by
    rw [← Fintype.prod_sum]
    simp [p.total]

/-- Selecting distinct positions of a product sample preserves the product law
on precisely the selected positions. -/
theorem independent_restrict [DecidableEq A] [DecidableEq I] [DecidableEq J]
    (p : Law A) (e : J ↪ I) :
    (p.independent I).map (fun x => fun j => x (e j)) = p.independent J := by
  classical
  apply extWeights
  funext target
  let factor (i : I) (a : A) :=
    if hi : ∃ j, e j = i then
      if a = target (Classical.choose hi) then p.weight a else 0
    else p.weight a
  have pointwise (x : I → A) :
      (p.independent I).weight x * (if (fun j => x (e j)) = target then 1 else 0) =
        ∏ i, factor i (x i) := by
    by_cases h : (fun j => x (e j)) = target
    · simp only [h, ite_true, mul_one, independent]
      apply prod_congr rfl
      intro i _
      by_cases hi : ∃ j, e j = i
      · have he := Classical.choose_spec hi
        have hv := congrFun h (Classical.choose hi)
        rw [he] at hv
        simp [factor, hi, hv]
      · simp [factor, hi]
    · simp only [h, ite_false, mul_zero]
      obtain ⟨j, hj⟩ : ∃ j, x (e j) ≠ target j :=
        not_forall.mp (fun hh => h (funext hh))
      let witness : ∃ k, e k = e j := ⟨j, rfl⟩
      have hj' : Classical.choose witness = j := e.injective (Classical.choose_spec witness)
      symm
      apply prod_eq_zero (mem_univ (e j))
      simp [factor, witness, hj', hj]
  have factorSum (i : I) :
      (∑ a, factor i a) =
        if hi : ∃ j, e j = i then p.weight (target (Classical.choose hi)) else 1 := by
    by_cases hi : ∃ j, e j = i <;> simp [factor, hi, p.total]
  have out (i : I) (_ : i ∈ (univ : Finset I)) (hi : i ∉ univ.map e) :
      ∑ a, factor i a = 1 := by
    have he : ¬∃ j, e j = i := by
      rintro ⟨j, hji⟩
      exact hi (mem_map.mpr ⟨j, mem_univ _, hji⟩)
    simp [factorSum, he]
  rw [weight_eq_indicator ((p.independent I).map _) target, map_expectation]
  simp only [pointwise]
  rw [← Fintype.prod_sum]
  rw [← prod_subset (show univ.map e ⊆ univ from subset_univ _) out, prod_map]
  change (∏ j, ∑ a, factor (e j) a) = ∏ j, p.weight (target j)
  apply prod_congr rfl
  intro j _
  let witness : ∃ k, e k = e j := ⟨j, rfl⟩
  have hj : Classical.choose witness = j := e.injective (Classical.choose_spec witness)
  simp [factorSum, witness, hj]

theorem independent_coord [DecidableEq A] [DecidableEq I] (p : Law A) (i : I) :
    (p.independent I).map (fun x => x i) = p := by
  classical
  let e : PUnit.{1} ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let evaluate := Equiv.funUnique PUnit.{1} A
  have hh := congrArg (fun q : Law (PUnit.{1} → A) => q.map evaluate) (p.independent_restrict e)
  rw [map_comp] at hh
  change (p.independent I).map (fun x => x i) = (p.independent PUnit.{1}).map evaluate at hh
  rw [hh]
  apply extWeights
  funext a
  rw [map_equiv_weight]
  change (∏ j : PUnit.{1}, p.weight (evaluate.symm a j)) = p.weight a
  simp [evaluate, Equiv.funUnique]

/-- Entropy is additive across copies in the product law. -/
theorem entropy_independent [DecidableEq A] [DecidableEq I] (p : Law A) :
    (p.independent I).entropy id = (Fintype.card I : ℝ) * p.entropy id := by
  let q := p.independent I
  have logTerm (x : I → A) :
      q.weight x * Real.log (q.weight x) =
        ∑ i, q.weight x * Real.log (p.weight (x i)) := by
    by_cases hz : q.weight x = 0
    · simp [hz]
    · have hp i (_ : i ∈ (univ : Finset I)) : p.weight (x i) ≠ 0 := by
        intro hi
        exact hz (prod_eq_zero (mem_univ i) hi)
      have hl : Real.log (q.weight x) = ∑ i, Real.log (p.weight (x i)) := Real.log_prod hp
      rw [hl, mul_sum]
  have coord (i : I) :
      ∑ x, q.weight x * Real.log (p.weight (x i)) =
        ∑ a, p.weight a * Real.log (p.weight a) := by
    have hh := q.map_expectation (fun x => x i) (fun a => Real.log (p.weight a))
    rw [show q.map (fun x => x i) = p from p.independent_coord i] at hh
    exact hh.symm
  change q.entropy id = _
  simp only [entropy, map_identity, logTerm]
  rw [sum_comm]
  simp [coord, nsmul_eq_mul, mul_neg]

#print axioms independent_restrict
#print axioms entropy_independent

end CircleFiniteProbability.Law
