import Mathlib

namespace HannaFactorial

open Filter Set
open scoped Topology

private noncomputable def envelope (n : ℕ) : ℝ := 1 - 25 * (1 / 64 - 1 / (n : ℝ))

private theorem envelope_lb (n : ℕ) : (39 : ℝ) / 64 ≤ envelope n := by
  unfold envelope
  have h : (0 : ℝ) ≤ 1 / n := by positivity
  linarith

private theorem envelope_ub {n : ℕ} (hn : 64 ≤ n) : envelope n ≤ 1 := by
  unfold envelope
  have h : (1 : ℝ) / n ≤ 1 / 64 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hn
  linarith

private theorem envelope_step {n : ℕ} (hn : 64 ≤ n) :
    envelope n + 25 / ((n : ℝ) * (n - 1 : ℕ)) = envelope (n - 1) := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [envelope, envelope, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  field_simp [ne_of_gt (sub_pos.mpr hnr)]
  ring

theorem converges_under_envelope (x : ℕ → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 ≤ x n)
    (hmono : ∀ n, 2 ≤ n → x n ≤ x (n + 1))
    (h₂ : (5 : ℝ) / 8 ≤ x 2) (h₆₄ : x 64 ≤ (7 : ℝ) / 4)
    (hstep : ∀ n, 65 ≤ n → (∀ k, 2 ≤ k → k < n → x k ≤ 3) →
      x n ≤ (1 + 25 / ((n : ℝ) * (n - 1 : ℕ))) * x (n - 1)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto x atTop (𝓝 L) := by
  have hmono' : Monotone (fun k : ℕ => x (k + 2)) :=
    monotone_nat_of_le_succ fun k => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hmono (k + 2) (by omega)
  have compare : ∀ {u v : ℕ}, 2 ≤ u → u ≤ v → x u ≤ x v := by
    intro u v hu huv
    have hh : u - 2 ≤ v - 2 := Nat.sub_le_sub_right huv 2
    simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel (hu.trans huv)] using hmono' hh
  have bound : ∀ n, 2 ≤ n → x n ≤ 3 ∧ (64 ≤ n → envelope n * x n ≤ (7 : ℝ) / 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h₂n
      by_cases hle : n ≤ 64
      · have h := (compare h₂n hle).trans h₆₄
        refine ⟨h.trans (by norm_num), fun hge => ?_⟩
        have hx : n = 64 := by omega
        subst n
        simpa [envelope] using h₆₄
      · have hn : 65 ≤ n := by omega
        have hprev := (ih (n - 1) (by omega) (by omega)).2 (by omega)
        have hstep' := hstep n hn (fun k hk hkn => (ih k hkn hk).1)
        have hlb := envelope_lb n
        have hub := envelope_ub (show 64 ≤ n by omega)
        have hnon : 0 ≤ envelope n := by linarith
        have hd : 0 ≤ (25 : ℝ) / ((n : ℝ) * (n - 1 : ℕ)) := by positivity
        have hmul : envelope n * (1 + 25 / ((n : ℝ) * (n - 1 : ℕ))) ≤ envelope (n - 1) := by
          rw [← envelope_step (show 64 ≤ n by omega), mul_add, mul_one]
          linarith only [mul_le_of_le_one_left hd hub]
        have hfinal : envelope n * x n ≤ (7 : ℝ) / 4 := calc
          _ ≤ envelope n * ((1 + 25 / ((n : ℝ) * (n - 1 : ℕ))) * x (n - 1)) :=
            mul_le_mul_of_nonneg_left hstep' hnon
          _ ≤ envelope (n - 1) * x (n - 1) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hmul (hpos _ (by omega))
          _ ≤ _ := hprev
        have hb := mul_le_mul_of_nonneg_right hlb (hpos n (by omega))
        exact ⟨by linarith [hb.trans hfinal], fun _ => hfinal⟩
  have hupper : BddAbove (range fun n : ℕ => x (n + 2)) :=
    ⟨3, fun y ⟨n, hy⟩ => hy ▸ (bound (n + 2) (by omega)).1⟩
  let L := ⨆ n : ℕ, x (n + 2)
  have hL : x 2 ≤ L := by simpa using le_ciSup hupper (0 : ℕ)
  refine ⟨L, by linarith, (tendsto_add_atTop_iff_nat 2).mp ?_⟩
  exact tendsto_atTop_ciSup hmono' hupper

end HannaFactorial
