import Variation.Remainder

/-!
# A uniform sum over a restricted set of cuts

Mark one child with weight equal to its order. The factor cancels
the reciprocal in `cut_law`. A restriction on a cut can inspect
the two orders, leaving the shapes independent at fixed orders.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset
open scoped Classical

def priceMark (P : ℕ → ℕ → Prop) (f : Tree → Tree → Tree → ℝ)
    (t u : Tree) :=
  marked (fun x a => x.order * if P x.order a.order then f x a u else 0) t

theorem priceMark_nonneg {P : ℕ → ℕ → Prop} {f : Tree → Tree → Tree → ℝ}
    (h : ∀ x a u, 0 ≤ f x a u) (t u : Tree) : 0 ≤ priceMark P f t u := by
  refine marked_nonneg fun x a _ => mul_nonneg (by positivity) ?_
  split
  · exact h _ _ _
  exact le_rfl

theorem priceMark_full (P Q : ℕ → ℕ → Prop) (f g : Tree → Tree → Tree → ℝ)
    {t u : Tree} {d : ℝ} (ht : 2 ≤ t.order) (hd : 0 ≤ d)
    (h : ∀ x a, Cut t x a →
      d ≤ (if P x.order a.order then f x a u else 0) +
          (if Q x.order a.order then g x a u else 0)) :
    t.order * d ≤ 2 * (priceMark P f t u + priceMark Q g t u) := by
  have v : marked (fun x _ => x.order * d) t ≤ priceMark P f t u + priceMark Q g t u := by
    rw [priceMark,priceMark,← marked_sum]
    refine marked_mono fun x a p => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h x a p) (by positivity)
  unfold marked at v
  rw [total.mul_right] at v
  have u : (2:ℝ) ≤ t.order := by exact_mod_cast ht
  have f := cuts_order t
  linarith only [v,congrArg (· * d) f, mul_le_mul_of_nonneg_right u hd]

def orders (n : ℕ) (P : ℕ → ℕ → Prop) := (Ico 1 n).filter fun i => P i (n-i)

theorem priceMark_mean (n m : ℕ) (P : ℕ → ℕ → Prop)
    (f : Tree → Tree → Tree → ℝ) :
    pair n m (priceMark P f) =
      ∑ i ∈ orders n P, pair i (n-i) (fun x a => mean m (f x a)) := by
  unfold priceMark orders
  rw [pair]
  simp_rw [mean_marked]
  rw [cut_law, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have pi : 0 < i := (mem_Ico.mp hi).1
  have a : (i : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff a, mul_comm]
  split
  · next c =>
    rw [← pair.mul]
    refine pair.cong fun x b hx hb => ?_
    simp only [hx,hb,c,if_true,mean.mul]
  · next c =>
    rw [mul_zero]
    refine Eq.trans ?_ (pair.const pi (show 0 < n-i by have := (mem_Ico.mp hi).2; omega) 0)
    refine pair.cong fun x b hx hb => ?_
    simp only [hx,hb,c,if_false,mul_zero,mean,total.const,zero_div]

theorem priceMark_le (n m : ℕ) {P : ℕ → ℕ → Prop} {f : Tree → Tree → Tree → ℝ}
    {k : ℕ} (c : (orders n P).card ≤ k) {D : ℝ} (p : 0 ≤ D)
    (h : ∀ i, 0 < i → i < n → P i (n-i) →
      pair i (n-i) (fun x a => mean m (f x a)) ≤ D) :
    pair n m (priceMark P f) ≤ k * D := by
  rw [priceMark_mean]
  have b : ∑ _ ∈ orders n P, D = (orders n P).card * D := by
    simp only [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) p)
  rw [← b]
  apply sum_le_sum
  intro i hi
  obtain ⟨l,r⟩ := mem_filter.mp hi
  exact h _ (mem_Ico.mp l).1 (mem_Ico.mp l).2 r

theorem orders_any (n : ℕ) (P : ℕ → ℕ → Prop) : (orders n P).card ≤ n :=
  le_trans (card_le_card (filter_subset _ _)) (by rw [Nat.card_Ico]; omega)

theorem orders_mem {n i : ℕ} {P : ℕ → ℕ → Prop} (h : i ∈ orders n P) :
    i ∈ Ico 1 n ∧ P i (n-i) := mem_filter.mp h

theorem orders_left (n k : ℕ) : (orders n (fun i _ => i ≤ k)).card ≤ k := by
  have e : orders n (fun i _ => i ≤ k) ⊆ Ico 1 (k+1) := by
    intro i h
    obtain ⟨a,b⟩ := orders_mem h
    exact mem_Ico.mpr ⟨(mem_Ico.mp a).1, Nat.lt_succ_of_le b⟩
  exact (card_le_card e).trans (by rw [Nat.card_Ico]; omega)

theorem orders_right (n k : ℕ) : (orders n (fun _ i => i ≤ k)).card ≤ k := by
  have e : orders n (fun _ i => i ≤ k) ⊆ Ico (n-k) n := by
    intro i h
    obtain ⟨a,b⟩ := orders_mem h
    exact mem_Ico.mpr ⟨by omega, (mem_Ico.mp a).2⟩
  exact (card_le_card e).trans (by rw [Nat.card_Ico]; omega)

end Variation
