import Sieve
namespace FactorPoset.Bounds
open Nat

noncomputable def cost (t k : ℕ) : ℝ :=
  ((t+k).factorial:ℝ) * 2^t * 9 / ((t.factorial:ℝ) * 3^t * 64)

lemma cost_pos (t k : ℕ) : 0 < cost t k := by
  have := factorial_pos (t+k)
  have := factorial_pos t
  unfold cost; positivity

lemma cost_step (t k : ℕ) :
    cost (t+1) k * (3*((t:ℝ)+1)) = cost t k * (2*(t+k+1:ℝ)) := by
  have ht := factorial_pos t
  unfold cost
  rw [show t+1+k = t+k+1 by omega,factorial_succ,factorial_succ,pow_succ,pow_succ]
  push_cast
  field_simp

lemma cost_up {t k : ℕ} (h : t < 2*k) : cost t k ≤ cost (t+1) k := by
  apply le_of_mul_le_mul_right _ (show 0 < 3*((t:ℝ)+1) by positivity)
  rw [cost_step]
  have : (t:ℝ)+1 ≤ 2*k := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by linarith) (cost_pos _ _).le

lemma cost_down {t k : ℕ} (h : 2*k ≤ t) : cost (t+1) k ≤ cost t k := by
  apply le_of_mul_le_mul_right _ (show 0 < 3*((t:ℝ)+1) by positivity)
  rw [cost_step]
  have : 2*(k:ℝ) ≤ t := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by linarith) (cost_pos _ _).le

theorem at_peak (t k : ℕ) : cost t k ≤ cost (2*k) k := by
  rcases le_total t (2*k) with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ t h ih => exact (cost_up h).trans ih
  · induction t, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => exact (cost_down h).trans ih

lemma peak_ratio (k : ℕ) :
    cost (2*(k+1)) (k+1) * (9*(2*k+1:ℝ)*(2*k+2:ℝ)) =
    cost (2*k) k * (4*(3*k+1:ℝ)*(3*k+2:ℝ)*(3*k+3:ℝ)) := by
  have ht := factorial_pos (2*k)
  unfold cost
  rw [show 2*(k+1)+(k+1)=2*k+k+3 by omega,show 2*(k+1)=2*k+2 by omega,
    factorial_succ (2*k+k+2),factorial_succ (2*k+k+1),factorial_succ (2*k+k),
    factorial_succ (2*k+1),factorial_succ (2*k),pow_add,pow_add]
  push_cast
  field_simp
  ring

lemma peak_step (k : ℕ) :
    cost (2*(k+1)) (k+1) ≤ cost (2*k) k * (3*(k+1:ℝ)) := by
  apply le_of_mul_le_mul_right _ (show 0 < 9*(2*k+1:ℝ)*(2*k+2:ℝ) by positivity)
  rw [peak_ratio,mul_assoc (cost (2*k) k)]
  apply mul_le_mul_of_nonneg_left _ (cost_pos _ _).le
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem peak_sieve (k : ℕ) : cost (2*k) k < (floorProd k:ℝ) := by
  induction k with
  | zero => norm_num [cost,floorProd]
  | succ k ih =>
    by_cases h : k < 11
    · have g : (2*(k+1)+(k+1)).factorial * 2^(2*(k+1))*9 <
          floorProd (k+1)*((2*(k+1)).factorial*3^(2*(k+1))*64) := by
        interval_cases k <;> decide +kernel
      unfold cost
      have := factorial_pos (2*(k+1))
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast g
    apply (peak_step k).trans_lt
    rw [floorProd,Finset.prod_range_succ,threshold,if_neg h]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact mul_lt_mul_of_pos_right ih (by positivity)

#print axioms at_peak
#print axioms peak_sieve
end FactorPoset.Bounds
