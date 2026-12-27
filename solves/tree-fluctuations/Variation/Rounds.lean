import Variation.Twice
import Variation.Start

/-!
# Repeating the two trials

For fixed error tolerance ε, choose B so large that the gain D below
exceeds one. Until success passes 1−ε, every multiplication of the
order by B increases success by at least a factor D.
-/

noncomputable section
namespace Variation
open Filter Real

theorem success_same (z : ℝ) (n : ℕ) :
    success z n n = chance n (fun t u => z < R t u) := by
  exact pair.cong fun t u _ _ => by unfold won; split_ifs <;> rfl

theorem success_threshold (n : ℕ) {v z : ℝ} (h : v ≤ z) :
    success z n n ≤ success v n n := by
  rw [success_same,success_same]
  exact chance_mono _ fun _ _ m => h.trans_lt m

def reward (B : ℕ) (ε : ℝ) := (1-2/(B:ℝ))^2*(1+ε)

theorem reward_gt {ε : ℝ} (he : 0 < ε) : ∃ B : ℕ, 2 ≤ B ∧ 1 < reward B ε := by
  obtain ⟨B,h⟩ := exists_nat_gt (max 2 (4*(1+ε)/ε))
  obtain ⟨p,q⟩ := max_lt_iff.mp h
  have z : 0 < (B:ℝ) := by linarith
  refine ⟨B,by exact_mod_cast p.le,?_⟩
  rw [div_lt_iff₀ he] at q
  unfold reward
  have h₁ : 4/(B:ℝ)*(1+ε) < ε := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ z]
    linarith only [q]
  rw [show 4/(B:ℝ) = 2*(2/(B:ℝ)) by ring] at h₁
  linarith only [h₁,mul_nonneg (sq_nonneg (2/(B:ℝ)))
    (show 0 ≤ 1+ε by positivity)]

theorem repeat_success {B s : ℕ} (hb : 2 ≤ B) (hs : 0 < s)
    {z ε : ℝ} (d : 1 < reward B ε) (k : ℕ)
    (h : success z (B^k*s) (B^k*s) ≤ 1-ε) :
    reward B ε ^ k * success z s s ≤ success z (B^k*s) (B^k*s) := by
  have pos : 0 < B := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    rw [pow_succ',pow_succ',mul_assoc (a := B),mul_assoc (a := reward B ε)]
    have u := (success_mono (by positivity : 0 < B^k*s)
      (Nat.le_mul_of_pos_left _ pos) (Nat.le_mul_of_pos_left _ pos) z).trans h
    refine (mul_le_mul_of_nonneg_left (ih u) (zero_lt_one.trans d).le).trans ?_
    refine le_trans ?_ (success_twice z hb (by positivity : 0 < B^k*s))
    rw [reward,mul_assoc,mul_comm (1+ε)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [u]) (success_nonneg _ _ _)) (sq_nonneg _)

end Variation
