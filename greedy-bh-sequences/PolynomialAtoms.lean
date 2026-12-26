module

public import BoundedCarries
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

open Set Polynomial
open scoped BigOperators

namespace GreedyQuasipolynomial

namespace IntAffine

def ofCoefficients {ι : Type*} [Fintype ι] (const : ℤ) (a : ι → ℤ) : IntAffine ι :=
  ⟨const, {
    toFun := fun v => ∑ j, a j*(v j : ℤ)
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
  }⟩

@[simp] theorem eval_ofCoefficients {ι : Type*} [Fintype ι] (const : ℤ) (a : ι → ℤ)
    (v : ι → ℕ) : (ofCoefficients const a).eval v = const + ∑ j, a j*(v j:ℤ) := rfl

private theorem ofCoefficients_bound {ι : Type*} [Fintype ι] (const : ℤ) (a : ι → ℤ)
    (v : ι → ℕ) {t : ℕ} (ht : 1 ≤ t) (hv : ∀ j, v j ≤ t) :
    |(ofCoefficients const a).eval v| ≤ (|const| + ∑ j, |a j|)*(t:ℤ) := by
  rw [eval_ofCoefficients]
  calc
    _ ≤ |const| + |∑ j, a j*(v j:ℤ)| := abs_add_le _ _
    _ ≤ |const| + ∑ j, |a j*(v j:ℤ)| :=
      by simpa only [add_comm] using
        add_le_add_left (Finset.abs_sum_le_sum_abs (fun j : ι => a j*(v j:ℤ)) Finset.univ) |const|
    _ ≤ |const| * (t:ℤ) + ∑ j, |a j| * (t:ℤ) := by
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (t:ℤ) by exact_mod_cast ht) (abs_nonneg const)
      · apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ)≤(v j:ℤ))]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv j) (abs_nonneg (a j))
    _ = _ := by rw [add_mul, Finset.sum_mul]

end IntAffine

/-- Evaluate the constant and weights at the common parameter. -/
def polynomialAffine {ι : Type*} [Fintype ι] (param : ι) (c : Polynomial ℤ)
    (a : ι → Polynomial ℤ) (v : ι → ℕ) : ℤ :=
  c.eval (v param : ℤ) + ∑ j, (a j).eval (v param : ℤ)*(v j:ℤ)

private theorem horner_eq_sum (t : ℤ) (n : ℕ) (e : ℕ → ℤ) :
    horner t (List.ofFn fun i : Fin n => e i.val) = ∑ i ∈ Finset.range n, e i * t^i := by
  rw [← Fin.sum_univ_eq_sum_range]
  induction n generalizing e with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.ofFn_succ, horner, Fin.sum_univ_succ]
    have ht := ih (fun i => e (i+1))
    change horner t (List.ofFn fun i : Fin n => e (i.val+1)) =
      ∑ i : Fin n, e (i.val+1)*t^i.val at ht
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [ht, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

private theorem polynomialAffine_horner {ι : Type*} [Fintype ι] (param : ι)
    (c : Polynomial ℤ) (a : ι → Polynomial ℤ) (v : ι → ℕ) {K : ℕ}
    (hc : c.natDegree < K) (ha : ∀ j, (a j).natDegree < K) :
    polynomialAffine param c a v =
      horner (v param:ℤ) (List.ofFn (fun i : Fin K =>
        (IntAffine.ofCoefficients (c.coeff i.val) (fun j => (a j).coeff i.val)).eval v)) := by
  let t : ℤ := v param
  rw [horner_eq_sum t K (fun i =>
    (IntAffine.ofCoefficients (c.coeff i) (fun j => (a j).coeff i)).eval v)]
  change c.eval t + (∑ j, (a j).eval t*(v j:ℤ)) = _
  simp only [IntAffine.eval_ofCoefficients, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Polynomial.eval_eq_sum_range' hc t]
  have hf (j : ι) := Polynomial.eval_eq_sum_range' (ha j) t
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range K)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Tests of polynomial-affine atoms are semilinear on tuples whose coordinates are
bounded by their parameter. Both equality and weak inequality are included. -/
theorem polynomialAffine_atom_semilinear {ι : Type*} [Fintype ι] (param : ι)
    (c : Polynomial ℤ) (a : ι → Polynomial ℤ) {D : Set (ι → ℕ)}
    (hD : IsSemilinearSet D) (ht : ∀ v ∈ D, 2 ≤ v param)
    (hbound : ∀ v ∈ D, ∀ j, v j ≤ v param) :
    IsSemilinearSet {v | v ∈ D ∧ polynomialAffine param c a v = 0} ∧
    IsSemilinearSet {v | v ∈ D ∧ 0 ≤ polynomialAffine param c a v} := by
  let K := max c.natDegree (Finset.univ.sup fun j => (a j).natDegree)+1
  have hc : c.natDegree < K :=
    Nat.lt_succ_of_le (le_max_left _ _)
  have ha (j : ι) : (a j).natDegree < K :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := fun j => (a j).natDegree) (Finset.mem_univ j)).trans
      (le_max_right _ _))
  let e (i : Fin K) := IntAffine.ofCoefficients (c.coeff i.val) (fun j => (a j).coeff i.val)
  let b (i : Fin K) : ℤ := |c.coeff i.val| + ∑ j, |(a j).coeff i.val|
  have hb (i : Fin K) : 0 ≤ b i := by
    dsimp [b]
    positivity
  let C : ℤ := ∑ i : Fin K, b i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hb i)
  have he : ∀ v ∈ D, ∀ x ∈ List.ofFn e, |x.eval v| ≤ C*(v param:ℤ) := by
    intro v hv x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have h := IntAffine.ofCoefficients_bound (c.coeff i.val) (fun j => (a j).coeff i.val)
      v (show 1 ≤ v param from (by omega : 1 ≤ 2).trans (ht v hv)) (hbound v hv)
    have hsum : b i ≤ C := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    exact h.trans (mul_le_mul_of_nonneg_right hsum (by positivity))
  have hpoly (v : ι → ℕ) : polynomialAffine param c a v =
    horner (v param : ℤ) ((List.ofFn e).map fun z => z.eval v) := by
    rw [List.map_ofFn]
    exact polynomialAffine_horner param c a v hc ha
  simp_rw [hpoly]
  exact ⟨bounded_horner_zero_semilinear param C hC (List.ofFn e) hD ht he,
    bounded_horner_nonneg_semilinear param C hC (List.ofFn e) hD ht he⟩

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.polynomialAffine_atom_semilinear
