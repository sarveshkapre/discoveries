import Variation.Loss

/-!
# When both trees have a cut with two large pieces

Use a union bound over every eligible pair of cuts. Independence
holds between the branch and remainder in the marked sum, so this
part of the failure probability costs a square.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

def floorLoss (s : ℕ) (z : ℝ) (t u : Tree) :=
  if s ≤ t.order ∧ s ≤ u.order then lost z t u else 0

def middle (s : ℕ) (z : ℝ) :=
  both (fun x y a b => floorLoss s z x y * floorLoss s z a b)

def splittable (s : ℕ) (t : Tree) :=
  ∃ x a, Cut t x a ∧ s ≤ x.order ∧ s ≤ a.order

theorem floorLoss_nonneg (s : ℕ) (z : ℝ) (t u : Tree) : 0 ≤ floorLoss s z t u := by
  unfold floorLoss
  split
  · exact (lost_bounds _ _ _).1
  exact le_rfl

theorem middle_nonneg (s : ℕ) (z : ℝ) (t u : Tree) : 0 ≤ middle s z t u :=
  both_pos _ _ fun _ _ _ _ _ _ => mul_nonneg (floorLoss_nonneg _ _ _ _) (floorLoss_nonneg _ _ _ _)

theorem middle_cover {s : ℕ} {t u : Tree} (p : splittable s t)
    (q : splittable s u) (z : ℝ) : lost z t u ≤ middle s z t u := by
  obtain ⟨x,a,v,hx,ha⟩ := p
  obtain ⟨y,b,w,hy,hb⟩ := q
  have pos (x y a b) : 0 ≤ floorLoss s z x y * floorLoss s z a b :=
    mul_nonneg (floorLoss_nonneg _ _ _ _) (floorLoss_nonneg _ _ _ _)
  have d : floorLoss s z x y * floorLoss s z a b ≤ middle s z t u :=
    le_trans (total.single (l := u.cuts) (f := fun r =>
      floorLoss s z x r.1 * floorLoss s z a r.2) (fun _ _ => pos _ _ _ _) w)
      (total.single (l := t.cuts) (f := fun r =>
        marked (fun y b => floorLoss s z r.1 y * floorLoss s z r.2 b) u)
        (fun _ _ => marked_nonneg fun _ _ _ => pos _ _ _ _) v)
  simp only [floorLoss,hx,hy,ha,hb,and_self,if_true] at d
  exact (lost_two v w z).trans d

theorem floorLoss_eval (s i j : ℕ) (z : ℝ) :
    pair i j (floorLoss s z) =
      if s ≤ i ∧ s ≤ j then loss z i j else 0 := by
  split
  · next p => exact pair.cong fun t u ht hu => by simp [floorLoss,ht,hu,p]
  · next p =>
    have q : pair i j (fun _ _ => 0) = 0 := by simp [pair,mean]
    refine Eq.trans (pair.cong ?_) q
    intro t u ht hu
    simp [floorLoss,ht,hu,p]

theorem floorLoss_bound {s : ℕ} (hs : 0 < s) (i j : ℕ) (z : ℝ) :
    pair i j (floorLoss s z) ≤ loss z s s := by
  rw [floorLoss_eval]
  split
  · next p => exact loss_mono hs p.1 p.2 z
  exact loss_nonneg _ _ _

private theorem double_cost {s : ℕ} (hs : 0 < s) (z : ℝ) (i j n : ℕ) :
    pair i j (floorLoss s z) * pair (n-i) (n-j) (floorLoss s z) / j / i ≤
      (loss z s s / s)^2 := by
  by_cases p : s ≤ i ∧ s ≤ j
  · have a : 0 < (s:ℝ) := by positivity
    have b := mul_le_mul (floorLoss_bound hs i j z) (floorLoss_bound hs (n-i) (n-j) z)
      (pair.nonneg fun _ _ _ _ => floorLoss_nonneg _ _ _ _) (loss_nonneg _ _ _)
    rw [div_pow, sq, sq, div_div]
    exact div_le_div₀ (by have := loss_nonneg z s s; positivity) b
      (by positivity) (mul_le_mul (Nat.cast_le.mpr p.2) (Nat.cast_le.mpr p.1)
        (by positivity) (by positivity))
  rw [floorLoss_eval,if_neg p,zero_mul,zero_div,zero_div]
  exact sq_nonneg _

theorem middle_bound {s : ℕ} (hs : 0 < s) (z : ℝ) (n : ℕ) :
    pair n n (middle s z) ≤ n*n*(loss z s s/s)^2 := by
  rw [middle, cut_product]
  simp_rw [div_eq_mul_inv, sum_mul]
  simp_rw [← div_eq_mul_inv]
  let c := (loss z s s / s)^2
  refine le_trans (b := ∑ _ ∈ Ico 1 n, ∑ _ ∈ Ico 1 n, c)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => double_cost hs _ _ _ _) ?_
  simp only [sum_const,nsmul_eq_mul,← mul_assoc]
  have a : ((Ico 1 n).card:ℝ) ≤ n := by exact_mod_cast
    (show (Ico 1 n).card ≤ n by rw [Nat.card_Ico]; omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul a a (by positivity) (by positivity)) (sq_nonneg _)

end Variation
