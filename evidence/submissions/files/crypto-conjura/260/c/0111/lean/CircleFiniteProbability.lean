import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

namespace CircleFiniteProbability

open scoped BigOperators

/-- A finite probability law is a nonnegative normalized mass function. Its
underlying outcome space can contain points of mass zero. -/
structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace Law

variable {Ω Α Β : Type*} [Fintype Ω] [Fintype Α] [Fintype Β]

@[ext] theorem extWeights {p q : Law Ω} (h : p.weight = q.weight) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem weight_le_one (p : Law Ω) (x : Ω) : p.weight x ≤ 1 := by
  classical
  rw [← p.total]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

/-- Averaging over the fibers of a map equals averaging on the original space. -/
theorem sum_fibers (mass : Ω → ℝ) (f : Ω → Α) [DecidableEq Α] (g : Α → ℝ) :
    ∑ a, ((∑ x ∈ Finset.univ.filter (fun x => f x = a), mass x) * g a) =
    ∑ x, mass x * g (f x) := by
  simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The law of a finite random variable under a finite source law. -/
def map [DecidableEq Α] (p : Law Ω) (f : Ω → Α) : Law Α where
  weight a := ∑ x ∈ Finset.univ.filter (fun x => f x = a), p.weight x
  nonneg a := Finset.sum_nonneg fun x _ => p.nonneg x
  total := by
    rw [← p.total]
    simpa only [mul_one] using sum_fibers p.weight f (fun _ => 1)

theorem map_expectation [DecidableEq Α] (p : Law Ω) (f : Ω → Α) (g : Α → ℝ) :
    ∑ a, (p.map f).weight a * g a = ∑ x, p.weight x * g (f x) :=
  sum_fibers p.weight f g

theorem map_positive [DecidableEq Α] (p : Law Ω) (f : Ω → Α)
    (x : Ω) (hx : 0 < p.weight x) : 0 < (p.map f).weight (f x) := by
  have h : p.weight x ≤ (p.map f).weight (f x) := by
    unfold map
    exact Finset.single_le_sum (fun y _ => p.nonneg y) (by simp)
  exact lt_of_lt_of_le hx h

noncomputable def entropy [DecidableEq Α] (p : Law Ω) (f : Ω → Α) : ℝ :=
  -(∑ a, (p.map f).weight a * Real.log ((p.map f).weight a))

theorem entropy_expected [DecidableEq Α] (p : Law Ω) (f : Ω → Α) :
    p.entropy f = -(∑ x, p.weight x * Real.log ((p.map f).weight (f x))) := by
  rw [entropy, map_expectation]

theorem entropy_nonneg [DecidableEq Α] (p : Law Ω) (f : Ω → Α) : 0 ≤ p.entropy f := by
  apply neg_nonneg.mpr
  exact Finset.sum_nonpos (fun a _ => mul_nonpos_of_nonneg_of_nonpos ((p.map f).nonneg a)
    (Real.log_nonpos ((p.map f).nonneg a) ((p.map f).weight_le_one a)))

/-- Extend a finite source law by a conditionally sampled outcome. -/
def extend (p : Law Ω) (kernel : Ω → Law Β) : Law (Ω × Β) where
  weight q := p.weight q.1 * (kernel q.1).weight q.2
  nonneg q := mul_nonneg (p.nonneg q.1) ((kernel q.1).nonneg q.2)
  total := by
    rw [Fintype.sum_prod_type]
    simpa only [← Finset.mul_sum, fun x => (kernel x).total, mul_one] using p.total

theorem extend_expectation (p : Law Ω) (kernel : Ω → Law Β) (g : Ω × Β → ℝ) :
    ∑ x, (p.extend kernel).weight x * g x =
      ∑ x, p.weight x * ∑ y, (kernel x).weight y * g (x, y) := by
  rw [Fintype.sum_prod_type]
  simp only [extend, Finset.mul_sum, mul_assoc]

theorem extend_map_fst [DecidableEq Ω] (p : Law Ω) (kernel : Ω → Law Β) :
    (p.extend kernel).map Prod.fst = p := by
  apply extWeights
  funext x
  have hh := (p.extend kernel).map_expectation Prod.fst (fun y => if y = x then 1 else 0)
  rw [extend_expectation] at hh
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  convert hh using 1
  simp only [Finset.sum_ite_irrel, fun z => (kernel z).total, Finset.sum_const_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

#print axioms map_expectation
#print axioms entropy_nonneg
#print axioms extend_map_fst

end Law

end CircleFiniteProbability
