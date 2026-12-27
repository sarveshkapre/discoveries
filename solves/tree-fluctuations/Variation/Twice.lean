import Variation.Increase

/-!
# Two independent chances from one cut

Mark a child on each side with probability proportional to its order.
For every cut in the central square, the branch and its complement
can each produce a success. Only the two trials at a fixed marked cut
are treated as independent. Competing cuts of one tree need not be.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

private def either (z : ℝ) (x y a b : Tree) :=
  won z x y + (1-won z x y) * won z a b

private theorem either_le {t u x y a b : Tree} (v : Cut t x a) (w : Cut u y b)
    (z : ℝ) : either z x y a b ≤ won z t u := by
  have h := R_join v w
  have px := R_nonneg x y
  have pa := R_nonneg a b
  unfold either won
  split_ifs <;> norm_num <;> linarith

private theorem either_mean (z : ℝ) {i j l m : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hl : 0 < l) (hm : 0 < m) :
    pair i j (fun x y => pair l m (either z x y)) =
      success z i j + (1-success z i j)*success z l m := by
  unfold either success
  simp only [pair.add,pair.mul,pair.const hl hm,pair_prod,pair.sub,pair.const hi hj]

private theorem either_floor {s i j l m : ℕ} (hs : 0 < s) (z : ℝ)
    (hi : s ≤ i) (hj : s ≤ j) (hl : s ≤ l) (hm : s ≤ m) :
    success z s s * (2-success z s s) ≤ pair i j (fun x y => pair l m (either z x y)) := by
  rw [either_mean z (hs.trans_le hi) (hs.trans_le hj) (hs.trans_le hl) (hs.trans_le hm)]
  have h := success_mono hs hi hj z
  have u := success_mono hs hl hm z
  have a := sub_nonneg.mpr (success_le z hs hs)
  have b := sub_nonneg.mpr (success_le z (hs.trans_le hi) (hs.trans_le hj))
  linarith only [mul_le_mul_of_nonneg_right h a,mul_le_mul_of_nonneg_left u b]

/-- If the window expands by B, all but a 2/B fraction in each
dimension have both pieces of size at least the original order. -/
theorem success_twice (z : ℝ) {B s : ℕ} (hb : 2 ≤ B) (hs : 0 < s) :
    (1-2/(B:ℝ))^2 * (success z s s * (2-success z s s)) ≤ success z (B*s) (B*s) := by
  let n := B*s
  let I := Ico s (n-s)
  have pp : 2*s ≤ n := Nat.mul_le_mul_right _ hb
  have sub : I ⊆ Ico 1 n := Ico_subset_Ico hs (Nat.sub_le _ _)
  let f := fun i j => pair i j (fun x y => pair (n-i) (n-j) (either z x y))
  let d := success z s s*(2-success z s s)
  have p (i j) : 0 ≤ f i j := by
    refine pair.nonneg fun x y _ _ => pair.nonneg fun a b _ _ => ?_
    exact add_nonneg (won_bounds _ _ _).1 (mul_nonneg
      (sub_nonneg.mpr (won_bounds _ _ _).2) (won_bounds _ _ _).1)
  have c : (I.card:ℝ)*(I.card*d) ≤ n*(n*success z n n) := by
    have eq : (I.card:ℝ)*(I.card*d) = ∑ _ ∈ I, ∑ _ ∈ I, d := by
      simp only [sum_const,nsmul_eq_mul]
    rw [eq]
    refine le_trans ?_ (cut_transfer n n (either z) (won z) (fun _ _ => (won_bounds _ _ _).1)
      (fun v w => either_le v w z))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun i _ _ =>
      sum_nonneg fun j _ => p i j)
    refine sum_le_sum fun i hi => le_trans ?_
      (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => p i j)
    refine sum_le_sum fun j hj => ?_
    obtain ⟨li,ri⟩ := mem_Ico.mp hi
    obtain ⟨lj,rj⟩ := mem_Ico.mp hj
    exact either_floor hs z li lj (by omega : s ≤ n-i) (by omega : s ≤ n-j)
  have b : 0 < B := by omega
  have pn : 0 < (n:ℝ) := by unfold n; positivity
  have card : (I.card:ℝ) = (n:ℝ)*(1-2/(B:ℝ)) := by
    have w : I.card + 2*s = n := by rw [Nat.card_Ico]; omega
    have e : (I.card:ℝ) + 2*s = (B:ℝ)*s := by exact_mod_cast w
    rw [show (n:ℝ) = B*(s:ℝ) by simp [n]]
    field_simp
    linarith
  rw [card] at c
  apply le_of_mul_le_mul_left _ (mul_pos pn pn)
  change (n:ℝ)*n*((1-2/(B:ℝ))^2 * d) ≤ n*n*success z n n
  linarith only [c]

end Variation
