import A225132Certificate

namespace InverseThueMorse

open Finset Set

noncomputable section

def term (x : ℝ) (n : ℕ) : ℝ := (signedBit n : ℝ) * x^n

def evaluated (x : ℝ) : ℝ := ∑' n, term x n

theorem signedBit_abs (n : ℕ) : |(signedBit n : ℝ)| ≤ 1 := by
  have hn : digitSum (n+1) % 2 ≤ 1 := by omega
  simp only [signedBit, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hn

theorem term_abs_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : |term x n| ≤ x^n := by
  rw [term, abs_mul, abs_of_nonneg (pow_nonneg hx n)]
  simpa using mul_le_mul_of_nonneg_right (signedBit_abs n) (pow_nonneg hx n)

theorem term_summable {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : Summable (term x) := by
  apply summable_norm_iff.mp
  apply (summable_geometric_of_lt_one hx hx').of_nonneg_of_le (fun _ => norm_nonneg _) _
  simpa only [Real.norm_eq_abs] using (term_abs_le hx)

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (N : ℕ) :
    |∑' i : ℕ, term x (i+N)| ≤ x^N/(1-x) := by
  have hgeom : Summable (fun i : ℕ => x^N * x^i) :=
    (summable_geometric_of_lt_one hx hx').mul_left _
  have hbound (i : ℕ) : |term x (i+N)| ≤ x^N * x^i := by
    rw [← pow_add, Nat.add_comm N i]
    exact term_abs_le hx _
  have hn : Summable (fun i : ℕ => ‖term x (i+N)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound)
  calc
    |∑' i : ℕ, term x (i+N)| ≤ ∑' i : ℕ, |term x (i+N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : ℕ, x^N * x^i := by
      apply Summable.tsum_le_tsum hbound _ hgeom
      simpa only [Real.norm_eq_abs] using hn
    _ = x^N/(1-x) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hx hx', div_eq_mul_inv]

private theorem prefix_cast (x : ℚ) (N : ℕ) :
    (prefixAt x N : ℝ) = ∑ n ∈ range N, term (x : ℝ) n := by
  simp [prefixAt, term]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem root_exists :
    ∃ r : ℝ, (rootLeft : ℝ) < r ∧ r < (rootRight : ℝ) ∧ evaluated r = 0 := by
  have hL : (0 : ℝ) < (rootLeft : ℝ) := by
    exact_mod_cast endpoints.1.trans endpoints.2.1
  have hR : (rootRight : ℝ) < 1 := by
    exact_mod_cast endpoints.2.2.2.1.trans endpoints.2.2.2.2
  have hLR : (rootLeft : ℝ) < (rootRight : ℝ) := by
    exact_mod_cast endpoints.2.2.1
  have h1 := tail_bound hL.le (hLR.trans hR) 128
  have h2 := tail_bound (hL.trans hLR).le hR 128
  have e1 := (term_summable hL.le (hLR.trans hR)).sum_add_tsum_nat_add 128
  have e2 := (term_summable (hL.trans hLR).le hR).sum_add_tsum_nat_add 128
  have s1 : ((rootLeft : ℝ)^128 / (1-(rootLeft : ℝ))) <
      (prefixAt rootLeft 128 : ℝ) := by exact_mod_cast signs.1
  have s2 : (prefixAt rootRight 128 : ℝ) <
      -((rootRight : ℝ)^128 / (1-(rootRight : ℝ))) := by exact_mod_cast signs.2
  rw [prefix_cast] at s1 s2
  have hp : 0 < evaluated (rootLeft : ℝ) := by
    unfold evaluated
    linarith [(abs_le.mp h1).1]
  have hn : evaluated (rootRight : ℝ) < 0 := by
    unfold evaluated
    linarith [(abs_le.mp h2).2]
  have hc : ContinuousOn evaluated (Icc (rootLeft : ℝ) (rootRight : ℝ)) := by
    apply continuousOn_tsum (u := fun n => (rootRight : ℝ)^n)
    · intro n
      unfold term
      fun_prop
    · exact summable_geometric_of_lt_one (hL.trans hLR).le hR
    · intro n x hx
      rw [Real.norm_eq_abs]
      calc
        _ ≤ x^n := term_abs_le (hL.le.trans hx.1) n
        _ ≤ _ := pow_le_pow_left₀ (hL.le.trans hx.1) hx.2 n
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hLR.le hc ⟨hn.le, hp.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 (by intro h; exact hp.ne' (h ▸ he)),
    lt_of_le_of_ne hr.2 (by intro h; exact hn.ne (h ▸ he)), he⟩

#print axioms root_exists

end
end InverseThueMorse
