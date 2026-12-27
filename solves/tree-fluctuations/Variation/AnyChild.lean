import Variation.Filtered
import Variation.Loss

/-!
# A chance to use a large branch on one side

One tree is held at order u. We try it against each child tree
of a tree with order m. A small marked child can be discarded.
If the child is large, it supplies a new trial. Taking expectations
after this choice avoids assuming a law for the largest child.
-/

noncomputable section
namespace Variation
open Variation.Tree

def noPartner (s : ℕ) (z : ℝ) :=
  priceMark (fun i _ => i ≤ s) (fun _ a u => avoids z a u)

def bigPartner (s : ℕ) (z : ℝ) :=
  priceMark (fun i _ => s < i) (fun x _ u => lost z x u)

theorem dry_charge (s : ℕ) (z : ℝ) {t : Tree} (ht : 2 ≤ t.order) (u : Tree) :
    t.order * avoids z t u ≤ 2 * (noPartner s z t u + bigPartner s z t u) := by
  refine priceMark_full _ _ _ _ ht (avoids_bounds _ _ _).1 ?_
  intro x a h
  by_cases e : x.order ≤ s
  · simp only [e,if_true,not_lt.mpr e,if_false,add_zero]
    exact avoids_small h z u
  simp only [e,if_false,lt_of_not_ge e,if_true,zero_add]
  exact avoids_large h z u

theorem average_rest (i j m : ℕ) {f : Tree → Tree → ℝ} (hi : 0 < i) :
    pair i j (fun _ a => mean m (f a)) = pair j m f := by
  unfold pair
  rw [mean.const hi]

theorem average_branch (i j m : ℕ) {f : Tree → Tree → ℝ} (hj : 0 < j) :
    pair i j (fun x _ => mean m (f x)) = pair i m f := by
  simp only [pair,mean.const hj]

theorem dry_recur {m u s : ℕ} (hm : 2 ≤ m) (z : ℝ)
    {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (small : ∀ i, 0 < i → i < m → i ≤ s → dry z (m-i) u ≤ A)
    (large : ∀ i, s < i → i < m → loss z i u ≤ B) :
    m * dry z m u ≤ 2 * (s * A + m * B) := by
  have w : pair m u (fun t v => (m:ℝ)*avoids z t v) ≤
      pair m u (fun t v => 2 * (noPartner s z t v + bigPartner s z t v)) :=
    pair.mono fun t v ht _ => by rw [← ht]; exact dry_charge s z (ht.symm ▸ hm) _
  rw [pair.mul,pair.mul,pair.add] at w
  refine w.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · apply priceMark_le m u (orders_left _ _) a
    intro i hi ri p
    rw [average_rest i (m-i) u hi]
    exact small i hi ri p
  · apply priceMark_le m u (orders_any _ _) b
    intro i _ ri p
    rw [average_branch i (m-i) u (by omega)]
    exact large i p ri

end Variation
