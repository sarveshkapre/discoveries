import Variation
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma estimate {p q r b : ℝ} (e : p+q+r ≤ b) (d : -b ≤ p+q+r)
    (h : |p| ≤ b ∨ |q| ≤ b) : |p|+|q| ≤ 3*b+|r| := by
  have a := le_abs_self r
  have c := neg_le_abs r
  rcases h with u|u
  · have hh := abs_le.mp u
    have z : |q| ≤ 2*b+|r| := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hh := abs_le.mp u
  have z : |p| ≤ 2*b+|r| := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

variable (G : Bag → Bag → Prop)
theorem paired_norm (c : Control G) (hx : High 1 x) (ne : x ≠ 0)
    {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ s ∈ cone x, |mu s| ≤ p ∨ |signed G s| ≤ p) :
    variation x mu + variation x (signed G) ≤ p := by
  have h1 : variation x mu + variation x (signed G) ≤
      (∑ s ∈ cone x, toll s) * (3*p) + variation x (scanned G x) := by
    unfold variation
    rw [Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s m
    have u := mem_cone.mp m
    have ns := card_pos.mp (nonzero_up (card_pos.mpr ne) u)
    have eq : mu s + signed G s + scanned G x s = spike s := by
      rw [mu,scanned,←extend_sum G ns m,split_row G (high_mono hx u) ns]
    have z : |mu s + signed G s + scanned G x s| ≤ p := by
      rw [eq,spike];split <;> simp <;> linarith
    rw [←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left
      (estimate (abs_le.mp z).2 (abs_le.mp z).1 (h s m)) (toll_ok s)
  have v := mul_le_mul_of_nonneg_right (volume hx ne) (show 0 ≤ 3*p by linarith)
  linarith [contraction G c hx ne,variation_pos x (signed G)]

def Polynomial (f : Bag → ℝ) :=
  ∃ k : ℕ, ∀ s : Bag, High 1 s → s ≠ 0 → |f s| ≤ (s.prod:ℝ)^k

theorem transfer (c : Control G) (k : ℕ)
    (h : ∀ s : Bag, High 1 s → s ≠ 0 →
      |mu s| ≤ (s.prod:ℝ)^k ∨ |signed G s| ≤ (s.prod:ℝ)^k)
    (hx : High 1 x) (ne : x ≠ 0) :
    |mu x| + |signed G x| ≤ (x.prod:ℝ)^(7+k) := by
  have a : (1:ℝ) ≤ x.prod := by exact_mod_cast (greater hx ne).le
  have y := paired_norm G c hx ne (one_le_pow₀ (n:=k) a) (by
    intro s m
    have u := mem_cone.mp m
    rw [up_prod u]
    exact h s (high_mono hx u) (card_pos.mp (nonzero_up (card_pos.mpr ne) u)))
  rw [pow_add]
  refine (add_le_add (evaluate hx mu) (evaluate hx (signed G))).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left y (by positivity)

theorem equivalent (c : Control G) : Polynomial mu ↔ Polynomial (signed G) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨7+k,fun s hs ne => ?_⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (transfer G c k (fun s a b => Or.inl (h s a b)) hs ne)
  rintro ⟨k,h⟩
  refine ⟨7+k,fun s hs ne => ?_⟩
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    (transfer G c k (fun s a b => Or.inr (h s a b)) hs ne)

#print axioms transfer
#print axioms equivalent
end Reverse

end
end FactorPoset.Filter
