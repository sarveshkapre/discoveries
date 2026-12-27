import Ranked.Cylinders

/-!
# The Ewens sampling formula and the tree product

A prescribed partition with class sizes b₁,…,bₖ has probability
∏(bᵢ−1)! / (∑bᵢ)! in a uniform permutation. We use that one-row
identity in its paintbox form. The resulting expression for a tree
telescopes, because each nonroot vertex occurs once as a child.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace Ranked

/-- A prescribed list of distinct box labels with their multiplicities. -/
def paint {ι : Type} [Fintype ι] (b : ι → ℕ) (a : ι ↪ ℕ) (w : Row) : ℝ :=
  ∏ i, w (a i) ^ b i

theorem paint_meas {ι : Type} [Fintype ι] (b : ι → ℕ) (a : ι ↪ ℕ) :
    Measurable (paint b a) :=
  Finset.measurable_prod univ fun i _ => (measurable_pi_apply (a i)).pow_const (b i)

def paint_mean (ν : Measure Row) {ι : Type} [Fintype ι] (b : ι → ℕ) (a : ι ↪ ℕ) : ℝ :=
  ∫ w, paint b a w ∂ν

theorem paint_nonneg {ν : Measure Row} (D : Deletion ν) {ι : Type} [Fintype ι]
    (b : ι → ℕ) (a : ι ↪ ℕ) : 0 ≤ paint_mean ν b a := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [D.support] with w h
  exact prod_nonneg fun _ _ => pow_nonneg (h _).1.le _

def partitionWeight {ι : Type} [Fintype ι] (b : ι → ℕ) : ℝ :=
  (∏ i, ((b i - 1).factorial : ℝ)) / (∑ i, b i).factorial

/-- Standard one-row input. It speaks only about sampling from a
probability vector. There is no tree, growth law or matching here. -/
def Ewens (ν : Measure Row) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : ι → ℕ), (∀ i, 0 < b i) →
    (∑' a : ι ↪ ℕ, ENNReal.ofReal (paint_mean ν b a)) = ENNReal.ofReal (partitionWeight b)

namespace Parents
variable {n : ℕ} (p : Parents n)

def counts (v : Vertex n) (j : Kids p v) := size p j.val.succ

theorem partition_product : (∏ v, partitionWeight (counts p v)) = (1:ℝ) / n.factorial := by
  let f := fun v => ((size p v-1).factorial : ℝ)
  have e (v : Vertex n) :
      partitionWeight (counts p v) = (∏ j : Kids p v, f j.val.succ) / f v := by
    have t : size p v - 1 = ∑ j, counts p v j := by
      rw [size_eq, Nat.add_sub_cancel_left]
      rfl
    unfold partitionWeight f
    rw [t]
    rfl
  simp only [e, prod_div_distrib]
  rw [Fintype.prod_fiberwise (prev p) (fun i => f i.succ), Fin.prod_univ_succ f]
  have h : 0 < ∏ i : Fin n, f i.succ := prod_pos fun _ _ =>
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have r : f 0 = n.factorial := by simp [f, size_root]
  rw [r]
  field_simp

/-- Count how many times each edge occurs in the list of paths. -/
theorem factor_paths (m : Vertex n → ℝ) (x : Fin n → ℝ) (root : m 0 = 1)
    (pos : ∀ v, 0 < m v) (step : ∀ i, m i.succ = m (prev p i) * x i) :
    (∏ v, m v) = ∏ i, x i ^ size p i.succ := by
  let b := fun v => m v ^ size p v
  have e : (∏ v, b v) = (∏ v, m v) * ∏ i, m (prev p i) ^ size p i.succ := by
    rw [← Fintype.prod_fiberwise (prev p) (fun i => m (prev p i) ^ size p i.succ),
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    have aux (j : Kids p v) : m (prev p j.val) = m v := congrArg m j.property
    simp only [aux, Finset.prod_pow_eq_pow_sum]
    unfold b
    rw [size_eq, pow_add, pow_one]
  have h : (∏ v, b v) =
      (∏ i, x i ^ size p i.succ) * ∏ i, m (prev p i) ^ size p i.succ := by
    rw [Fin.prod_univ_succ b]
    simp only [b, root, one_pow, one_mul, step, mul_pow, prod_mul_distrib]
    exact mul_comm _ _
  exact mul_right_cancel₀ (ne_of_gt (prod_pos fun i _ => pow_pos (pos (prev p i)) _)) (e.symm.trans h)

theorem factor_weight {Ω : Type*} {Z : Array Ω} {ω : Ω} (a : Label p) (t : Host)
    (pos : ∀ v, 0 < weight Z t v ω) :
    (∏ v, weight Z t (address p a v) ω) =
      ∏ v, paint (counts p v) (a v) (Z (t,address p a v) ω) := by
  let x := fun i => Z (t,address p a (prev p i)) ω (rank p a i)
  have step (i : Fin n) : weight Z t (address p a i.succ) ω =
      weight Z t (address p a (prev p i)) ω * x i := by
    rw [address_succ, weight, mass_append, List.nil_append, mass, mass, mul_one]
    rfl
  rw [factor_paths p _ x (by rw [address_zero]; rfl) (fun _ => pos _) step,
    ← Fintype.prod_fiberwise (prev p) (fun i => x i ^ size p i.succ)]
  apply prod_congr rfl
  intro v _
  unfold paint
  apply prod_congr rfl
  intro j _
  rcases j with ⟨i,rfl⟩
  rfl

end Parents
end Ranked
