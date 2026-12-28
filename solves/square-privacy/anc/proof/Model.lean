import Moments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Uniform conditional rows. The free coordinates determine the final share by
subtraction. The parameter `k` counts observed shares, so there are `k + 2` seats. -/

noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Uniform finite average. -/
def av (f : U → ℝ) := (∑ i, f i) / Fintype.card U

lemma av_congr {f g : U → ℝ} (h : ∀ i, f i = g i) : av f = av g :=
  congrArg av (funext h)

lemma av_equiv (e : U ≃ V) (f : V → ℝ) :
    av (fun i => f (e i)) = av f := by
  unfold av
  rw [Fintype.sum_equiv e _ f (fun _ => rfl), Fintype.card_congr e]

@[simp] lemma av_const [Nonempty U] (c : ℝ) : av (fun _ : U => c) = c := by
  have h : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  simp [av, nsmul_eq_mul, mul_comm, h.ne']

lemma av_mul (a : ℝ) (f : U → ℝ) : av (fun x => a * f x) = a * av f := by
  rw [av, ← mul_sum, av, mul_div_assoc]

lemma av_add (f g : U → ℝ) : av (fun x => f x + g x) = av f + av g := by
  rw [av, sum_add_distrib, add_div]
  rfl

lemma av_sub (f g : U → ℝ) : av (fun x => f x - g x) = av f - av g := by
  rw [av, sum_sub_distrib, sub_div]
  rfl

lemma av_comm (f : U → V → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

lemma av_prod (f : U × V → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  unfold av
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

lemma av_mono {f g : U → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma av_cons {n : ℕ} (f : (Fin (n+1) → U) → ℝ) :
    av f = av (fun x => av (fun z : Fin n → U => f (Fin.cons x z))) := by
  rw [← av_equiv (Fin.consEquiv (fun _ => U)) f, av_prod]
  rfl

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- A slightly broader class than homogeneous planar quadratics.
The converse needs only the pairing identity, permutation differences and doubling. -/
structure Planar (F : G → G) : Prop where
  zero : F 0 = 0
  double : Function.Bijective (fun x : G => x+x)
  pair : ∀ x y, F (x+y) + F (x-y) = (F x + F x) + (F y + F y)
  diff : ∀ a, a ≠ 0 → Function.Bijective (fun x => F (x+a) - F x)

/-- Moment of the free coordinates with one last coordinate enforcing sum s. -/
def moment (F : G → G) {n : ℕ} (s : G) (z : Fin n → G) :=
  (∑ i, F (z i)) + F (s - ∑ i, z i)

/-- Mean sign for a moment offset u and total share sum s, with n free entries. -/
def table (F : G → G) (f : G → ℝ) (n : ℕ) (s u : G) :=
  av fun z : Fin n → G => f (u + moment F s z)

@[simp] lemma table_zero (F : G → G) (f : G → ℝ) (s u : G) :
    table F f 0 s u = f (u + F s) := by simp [table, moment]

omit [Fintype G] in
lemma moment_cons (F : G → G) {n : ℕ} (s x : G) (z : Fin n → G) :
    moment F s (Fin.cons x z) = F x + moment F (s-x) z := by
  simp [moment, Fin.sum_univ_succ, sub_add_eq_sub_sub, add_assoc]

lemma table_step (F : G → G) (f : G → ℝ) (n : ℕ) (s u : G) :
    table F f (n+1) s u = av fun x => table F f n (s-x) (u+F x) := by
  unfold table
  rw [av_cons]
  simp_rw [moment_cons, add_assoc]

/-- Mean sign among the completions of an actual ordered observation. -/
def localMean (F : G → G) (f : G → ℝ) {k : ℕ} (z : Fin k → G) :=
  av fun x => f (moment F 0 (Fin.cons x z))

lemma local_eq (F : G → G) (f : G → ℝ) {k : ℕ} (z : Fin k → G) :
    localMean F f z = table F f 1 (-(∑ i, z i)) (∑ i, F (z i)) := by
  rw [table_step]
  refine av_congr fun x => ?_
  rw [table_zero]
  congr 1
  simp [moment, Fin.sum_univ_succ, sub_eq_add_neg, add_left_comm, add_comm]

lemma marginal (F : G → G) (f : G → ℝ) (k : ℕ) :
    table F f (k+1) 0 0 = av (fun z : Fin k → G => localMean F f z) := by
  unfold table localMean
  rw [av_cons, av_comm]
  simp only [zero_add]

/-- Uniform row weights for a sign b. For ±1 inputs this is twice the indicator. -/
def weight (b t : ℝ) := 1 + b * t

/-- Conditional probability of an ordered view, computed from actual row weights. -/
def prob (F : G → G) (f : G → ℝ) {k : ℕ} (z : Fin k → G) (b : ℝ) :=
  (∑ x : G, weight b (f (moment F 0 (Fin.cons x z)))) /
    (∑ w : Fin (k+1) → G, weight b (f (moment F 0 w)))

lemma sum_av [Nonempty U] (f : U → ℝ) :
    ∑ x, f x = (Fintype.card U : ℝ) * av f := by
  have h : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [av, mul_div_cancel₀ _ h.ne']

lemma prob_eq (F : G → G) (f : G → ℝ) {k : ℕ} (z : Fin k → G) (b : ℝ) :
    prob F f z b = (Fintype.card G : ℝ) / Fintype.card (Fin (k+1) → G) *
      (weight b (localMean F f z) / weight b (table F f (k+1) 0 0)) := by
  unfold prob
  rw [sum_av, sum_av (U := Fin (k+1) → G), mul_div_mul_comm]
  simp only [weight, av_add, av_const, av_mul, localMean, table, zero_add]

/-- Both secrets have nonempty support, and each maximal view satisfies
both weak-privacy inequalities. Smaller events follow by summation. -/
def PrivateAt (F : G → G) (f : G → ℝ) (k : ℕ) (p : ℝ) : Prop :=
  |table F f (k+1) 0 0| < 1 ∧ ∀ z : Fin k → G,
    p * prob F f z 1 ≤ prob F f z (-1) ∧ p * prob F f z (-1) ≤ prob F f z 1

/-- Algebraic form with reciprocal error w. -/
def Cap (w y t : ℝ) : Prop := w * |y-t| ≤ 1-t*y

theorem private_iff {w : ℝ} (hw : 1 < w) (F : G → G) (f : G → ℝ) (k : ℕ) :
    PrivateAt F f k ((w-1)/(w+1)) ↔ |table F f (k+1) 0 0| < 1 ∧
      ∀ z : Fin k → G, Cap w (localMean F f z) (table F f (k+1) 0 0) := by
  unfold PrivateAt
  refine and_congr_right fun ht => forall_congr' fun z => ?_
  rw [prob_eq, prob_eq, mul_left_comm, mul_left_comm ((w-1)/(w+1)) (_ / _ : ℝ) (_ / _)]
  have hc : (0:ℝ) < (Fintype.card G : ℝ) / Fintype.card (Fin (k+1) → G) := by
    exact div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  rw [mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
  generalize localMean F f z = y
  generalize table F f (k+1) 0 0 = t at *
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  have h₃ : 0 < 1 + t := by linarith
  have h₄ : 0 < 1 - t := by linarith
  have h₅ : 0 < w+1 := by linarith
  simp only [weight, one_mul, neg_one_mul, ← sub_eq_add_neg, Cap]
  have hab : w * |y-t| = |w * (y-t)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < w)]
  rw [hab, abs_le]
  field_simp
  constructor
  · rintro ⟨a,b⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    constructor <;> linarith

end WeakPrivacy.Square
