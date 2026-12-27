import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Counting independent colours without assuming independent optima

An optimal family of child tuples is fixed before colouring the children.
For two disjoint tuples the joint probability of an all-red first tuple
and an all-blue second tuple is computed exactly. The two optima after
colouring may be dependent; they need only dominate the retained scores.
-/

noncomputable section
open Finset Function
namespace PA.Colour

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

/-- Average over independent uniform three-colourings of `A`. -/
def avg (f : (A → Fin 3) → ℝ) : ℝ :=
  ∑ σ, ((1:ℝ)/3) ^ Fintype.card A * f σ

/-- An assignment satisfying all the constraints gets score one. -/
def solid (s : Finset A) (c : Fin 3) (σ : A → Fin 3) : ℝ :=
  ∏ i ∈ s, if σ i = c then (1:ℝ) else 0

omit [Fintype A] [DecidableEq A] in
theorem solid_nonneg (s : Finset A) (c : Fin 3) (σ : A → Fin 3) :
    0 ≤ solid s c σ := by
  apply prod_nonneg
  intro i _
  split <;> norm_num

theorem average_product (f : A → Fin 3 → ℝ) :
    avg (fun σ => ∏ i, f i (σ i)) = ∏ i, ((1:ℝ)/3) * ∑ c, f i c := by
  unfold avg
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.prod_sum, mul_sum]

theorem weights_sum :
    (∑ _σ : A → Fin 3, ((1:ℝ)/3) ^ Fintype.card A) = 1 := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem jensen (r : ℕ) {f : (A → Fin 3) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    avg f ^ r ≤ avg (fun σ => f σ ^ r) := by
  simpa only [avg, smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) r).map_sum_le (p := f)
      (fun _ _ => by positivity) (weights_sum (A := A)) (fun σ _ => hf σ)

omit [Fintype A] in
private theorem single_coordinate (s t : Finset A) (h : Disjoint s t) (i : A) :
    (1:ℝ)/3 * (∑ c : Fin 3,
      (if i ∈ s then if c = 0 then (1:ℝ) else 0 else 1) *
      (if i ∈ t then if c = 1 then (1:ℝ) else 0 else 1)) =
      (if i ∈ s then 1/3 else 1) * (if i ∈ t then 1/3 else 1) := by
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun ht => disjoint_left.mp h hs ht
    simp [hs, ht]
  · by_cases ht : i ∈ t <;> norm_num [hs, ht]

/-- The computation is over all children, including those outside both
tuples. A child in neither tuple contributes exactly one. -/
theorem red_blue {s t : Finset A} (h : Disjoint s t) :
    avg (fun σ => solid s 0 σ * solid t 1 σ) = ((1:ℝ)/3)^s.card * (1/3)^t.card := by
  let f : A → Fin 3 → ℝ := fun i c =>
    (if i ∈ s then if c = 0 then 1 else 0 else 1) *
    (if i ∈ t then if c = 1 then 1 else 0 else 1)
  calc
    _ = avg (fun σ => ∏ i, f i (σ i)) := by
      simp only [solid, f, prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = _ := by
      rw [average_product]
      simp only [f, single_coordinate s t h, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

/-- Total weight of the tuples retained by a single colour. -/
def score (u : I → Finset A) (w : I → ℝ) (c : Fin 3) (σ : A → Fin 3) : ℝ :=
  ∑ i, w i * solid (u i) c σ

omit [Fintype A] [DecidableEq A] in
theorem score_nonneg (u : I → Finset A) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (c : Fin 3) (σ : A → Fin 3) : 0 ≤ score u w c σ :=
  sum_nonneg (fun i _ => mul_nonneg (hw i) (solid_nonneg _ _ _))

omit [Fintype I] in
private theorem pair_lower {k : ℕ} {u : I → Finset A} {w : I → ℝ}
    (size : ∀ i, (u i).card = k) (disj : Pairwise (Disjoint on u))
    (hw : ∀ i, 0 ≤ w i) (i j : I) [DecidableEq I] :
    ((1:ℝ)/3)^(2*k) * (w i * w j - if j = i then w i ^ 2 else 0) ≤
    avg (fun σ => (w i * solid (u i) 0 σ) * (w j * solid (u j) 1 σ)) := by
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, sq, sub_self, mul_zero]
    apply sum_nonneg
    exact fun σ _ => mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (hw _) (solid_nonneg _ _ _)) (mul_nonneg (hw _) (solid_nonneg _ _ _)))
  · have eq : avg (fun σ => (w i * solid (u i) 0 σ) * (w j * solid (u j) 1 σ)) =
        (w i * w j) * avg (fun σ => solid (u i) 0 σ * solid (u j) 1 σ) := by
      unfold avg
      rw [mul_sum]
      apply sum_congr rfl
      intro σ _
      ring
    rw [eq, red_blue (disj (Ne.symm h)), size, size, if_neg h, sub_zero, two_mul, pow_add]
    exact le_of_eq (mul_comm _ _)

/-- Pair the distinct retained tuples. Diagonal terms are dropped. -/
theorem score_product {k : ℕ} {u : I → Finset A} {w : I → ℝ}
    (size : ∀ i, (u i).card = k) (disj : Pairwise (Disjoint on u)) (hw : ∀ i, 0 ≤ w i) :
    ((1:ℝ)/3)^(2*k) * ((∑ i, w i)^2 - ∑ i, w i ^ 2) ≤
      avg (fun σ => score u w 0 σ * score u w 1 σ) := by
  classical
  calc
    _ = ∑ i, ∑ j, ((1:ℝ)/3)^(2*k) * (w i * w j - if j = i then w i ^ 2 else 0) := by
      simp only [← mul_sum, sum_sub_distrib, Fintype.sum_ite_eq', ← sum_mul, sq]
    _ ≤ ∑ i, ∑ j, avg (fun σ =>
          (w i * solid (u i) 0 σ) * (w j * solid (u j) 1 σ)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair_lower size disj hw i j
    _ = _ := by
      simp only [avg, score, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset (A → Fin 3)))]
      exact sum_congr rfl fun _ _ => sum_comm

end PA.Colour
