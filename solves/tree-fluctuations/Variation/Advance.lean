import Variation.Lazy

/-!
# Let both hosts continue

Run the lazy step with global budgets n through n+k−1. One old
vertex acquires a child with probability at least k/(n+k). This
coarse bound avoids separate cases for a one-vertex initial tree.
-/

noncomputable section
namespace Variation.Tree

def after : ℕ → ℕ → (Tree → ℝ) → Tree → ℝ
  | _, 0, f => f
  | n, k+1, f => step n (after (n+1) k f)

theorem mean_after {n : ℕ} (hn : 0 < n) (k : ℕ) (f : Tree → ℝ) :
    mean n (after n k f) = mean (n+k) f := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [after, mean_step hn, ih (by omega), Nat.add_right_comm,Nat.add_assoc]

theorem after_mono {t : Tree} {n : ℕ} (ht : t.order ≤ n) (k : ℕ) {f g : Tree → ℝ}
    (h : ∀ z : Tree, z.order ≤ n+k → f z ≤ g z) : after n k f t ≤ after n k g t := by
  induction k generalizing n t with
  | zero => exact h t ht
  | succ k ih =>
    rw [after,after]
    exact step_mono ht fun z hz => ih hz fun u hu => h u (by omega)

theorem after_const {n : ℕ} (hn : 0 < n) (k : ℕ) (c : ℝ) (t : Tree) :
    after n k (fun _ => c) t = c := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [after, show after (n+1) k (fun _ => c) = fun _ => c from
      funext (ih (n := n+1) (by omega)),step_const hn]

theorem after_swap {n m : ℕ} (hn : 0 < n) (k : ℕ) (t : Tree)
    (f : Tree → Tree → ℝ) :
    mean m (fun u => after n k (fun z => f z u) t) =
      after n k (fun z => mean m (f z)) t := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    simp only [after, step, mean.add, mean.div, mean.commute, mean.mul, ih (by omega : 0 < n+1)]

theorem Cut.after_sum {t x a : Tree} {n : ℕ} (p : Cut t x a) (ht : t.order ≤ n)
    (k : ℕ) (f g h : Tree → ℝ)
    (split : ∀ z : Tree, z.order ≤ n+k → ∀ v w, Cut z v w → g v + h w ≤ f z) :
    after n k g x + after n k h a ≤ after n k f t := by
  induction k generalizing n t x a with
  | zero => exact split t ht x a p
  | succ k ih =>
    rw [after,after,after]
    refine p.step_sum ht _ _ _ fun z hz v w q => ?_
    exact ih q hz fun y hy => split y (by omega)

/-- Probability guaranteed for a new child at each marked vertex. -/
def hit (n k : ℕ) : ℝ := k / ((n:ℝ)+k)

theorem hit_nonneg (n k : ℕ) : 0 ≤ hit n k := by unfold hit; positivity

theorem hit_le {n : ℕ} (hn : 0 < n) (k : ℕ) : hit n k ≤ 1 := by
  rw [hit,div_le_iff₀ (by positivity)]
  simp

theorem hit_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    hit n (k+1) ≤ (1+((n:ℝ)-1)*hit (n+1) k)/n := by
  simp only [hit, Nat.cast_add, Nat.cast_one, add_assoc,add_comm 1 (k:ℝ)]
  field_simp
  linarith

/-- An unused child is worth an additional c in the new tree. -/
def bonus (c : ℝ) (t : Tree) := if t = tip then (1:ℝ) else 1+c

theorem bonus_paid {t : Tree} {n : ℕ} (ht : t.order ≤ n) (k : ℕ)
    (c : ℝ) (hc : 0 ≤ c) :
    1+c*hit n k ≤ after n k (bonus c) t ∧
      (t ≠ tip → 1+c ≤ after n k (bonus c) t) := by
  have hn := t.pos.trans_le ht
  induction k generalizing t n with
  | zero =>
    rw [after]
    by_cases e : t = tip <;> simp [bonus,hit,e,hc]
  | succ k ih =>
    let f := fun z => if z = tip then (1:ℝ) else 1+c
    have p : (t.order:ℝ) * (1+c) ≤ total t.grow (after (n+1) k f) := by
      rw [← grow_len t, ← total.const t.grow (1+c)]
      refine total.mono fun z hz => ?_
      have le : z.order ≤ n+1 := by rw [grow_order hz]; omega
      apply (ih le (by omega)).2
      intro e
      have := grow_order hz
      have := t.pos
      subst z
      rw [order_tip] at *
      omega
    change 1 + c * hit n (k+1) ≤ step n (after (n+1) k f) t ∧
      (t ≠ tip → 1+c ≤ step n (after (n+1) k f) t)
    have d : 0 ≤ (n:ℝ)-t.order := sub_nonneg.mpr (Nat.cast_le.mpr ht)
    have large (e : t ≠ tip) : 1+c ≤ step n (after (n+1) k f) t := by
      rw [step, le_div_iff₀ (by positivity)]
      have w : 1+c ≤ after (n+1) k f t := (ih (by omega : t.order ≤ n+1) (by omega)).2 e
      linarith only [p,mul_le_mul_of_nonneg_left w d]
    refine ⟨?_,large⟩
    by_cases e : t = tip
    · subst t
      rw [step, le_div_iff₀ (by positivity)]
      have w : 1+c*hit (n+1) k ≤ after (n+1) k f tip :=
        (ih (by simp : tip.order ≤ n+1) (by omega)).1
      have g := mul_le_mul_of_nonneg_left w d
      have v := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (hit_step hn k)
      rw [order_tip,Nat.cast_one] at g p ⊢
      linarith only [g,p,mul_le_mul_of_nonneg_left v hc]
    · exact le_trans (by nlinarith [hit_le hn (k+1)]) (large e)

end Variation.Tree
