import Variation.Free

/-!
# Forcing many useful branches

Weight the mark of a child by the probability that a uniform vertex
lands in that branch. The factor i cancels the intensity 1/i from
the cut law. This gives a simple rectangular average on the grid.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

def surplus (z : ℝ) (t u : Tree) := max 0 (R t u - z)

def excess (n m : ℕ) (z : ℝ) := pair n m (surplus z)

theorem excess_nonneg (n m : ℕ) (z : ℝ) : 0 ≤ excess n m z :=
  pair.nonneg fun _ _ _ _ => le_max_left _ _

/-- We can use an independent average of the two branches before taking the positive part. -/
theorem pay_once {i j n m : ℕ} (hi : 0 < i) (hj : 0 < j)
    {v : ℝ} (hv : v ≤ r i j) (z : ℝ) :
    excess n m (z-v) ≤ pair i j (fun x y => pair n m
      (fun a b => max 0 (R x y + R a b - z))) := by
  have lower (a b : Tree) :
      surplus (z-v) a b ≤ pair i j (fun x y => max 0 (R x y + R a b - z)) := by
    refine max_le (pair.nonneg fun _ _ _ _ => le_max_left _ _) ?_
    have h : pair i j (fun x y => R x y + R a b - z) = r i j + R a b - z := by
      rw [pair.sub, pair.add,pair.const hi hj,pair.const hi hj]
      rfl
    exact (show R a b - (z-v) ≤ _ by linarith [h]).trans
      (pair.mono (n := i) (m := j) (f := fun x y => R x y + R a b - z)
        (fun _ _ _ _ => le_max_right _ _))
  unfold excess
  refine (pair.mono (n := n) (m := m) (fun a b _ _ => lower a b)).trans_eq ?_
  unfold pair
  have s (a : Tree) :
      mean m (fun b => mean i (fun x => mean j (fun y => max 0 (R x y + R a b - z)))) =
      mean i (fun x => mean j (fun y => mean m (fun b => max 0 (R x y + R a b - z)))) := by
    rw [mean.swap]
    exact mean.cong fun x _ => mean.swap _ _ _
  simp_rw [s]
  rw [mean.swap]
  exact mean.cong fun x _ => mean.swap _ _ _

def weighted (f : Tree → Tree → Tree → Tree → ℝ) (x y a b : Tree) :=
  (x.order:ℝ) * (y.order * f x y a b)

private theorem weighted_sum (t u : Tree) (f : Tree → Tree → Tree → Tree → ℝ)
    {d : ℝ} (p : 0 ≤ d) (w : ∀ x y a b, Cut t x a → Cut u y b → f x y a b ≤ d) :
    both (weighted f) t u ≤ t.order * (u.order * d) := by
  refine (both_mono (t := t) (u := u)
    (g := fun x y _ _ => (x.order:ℝ)*(y.order*d)) (fun x y a b v g =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (w x y a b v g) (by positivity)) (by positivity))).trans ?_
  have le (v : Tree) : total v.cuts (fun x => x.1.order) ≤ v.order := by
    linarith only [cuts_order v]
  simp only [both,marked,total.mul,total.mul_right]
  exact mul_le_mul (le t) (mul_le_mul_of_nonneg_right (le u) p)
    (mul_nonneg (total.nonneg fun _ _ => by positivity) p) (by positivity)

/-- Any nonnegative statistic that dominates a reward after every cut
also dominates this average on the rectangular grid. -/
theorem cut_transfer (n m : ℕ) (f : Tree → Tree → Tree → Tree → ℝ)
    (d : Tree → Tree → ℝ) (p : ∀ t u, 0 ≤ d t u)
    (gain : ∀ {t u x y a b}, Cut t x a → Cut u y b → f x y a b ≤ d t u) :
    (∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 m, pair i j (fun x y => pair (n-i) (m-j) (f x y))) ≤
      n * (m * pair n m d) := by
  have w : pair n m (both (weighted f)) ≤ pair n m
      (fun t u => (n:ℝ) * (m * d t u)) :=
    pair.mono fun t u ht hu => by
      rw [← ht,← hu]
      exact weighted_sum t u f (p t u) (fun _ _ _ _ v z => gain v z)
  rw [pair.mul,pair.mul,double_cut] at w
  refine le_trans (le_of_eq ?_) w
  refine sum_congr rfl fun i hi => ?_
  have pi : 0 < i := (mem_Ico.mp hi).1
  rw [eq_div_iff (by positivity : (i:ℝ) ≠ 0),sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have pj : 0 < j := (mem_Ico.mp hj).1
  rw [eq_div_iff (by positivity : (j:ℝ) ≠ 0)]
  rw [mul_comm _ (i:ℝ),mul_comm _ (j:ℝ),mul_left_comm,← pair.mul, ← pair.mul]
  refine pair.cong fun t u ht hu => ?_
  unfold weighted
  simp only [ht,hu,pair.mul]

theorem uniform_strip (n m : ℕ) (z : ℝ) :
    (∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 m, pair i j (fun x y => pair (n-i) (m-j)
      (fun a b => max 0 (R x y + R a b - z)))) ≤ n * (m * excess n m z) :=
  cut_transfer n m (fun x y a b => max 0 (R x y + R a b - z))
    (surplus z) (fun _ _ => le_max_left _ _) fun v w =>
      max_le_max le_rfl (sub_le_sub_right (R_join v w) _)

end Variation
