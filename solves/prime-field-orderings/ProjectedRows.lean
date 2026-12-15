import Mathlib

namespace PrimeWalk

/-- Exact squared length of the projection of a binary row off the
all-ones vector. The final inequality uses the discrete maximum. -/
theorem projected_row {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) :
    (∑ i : Fin m, ((if i ∈ S then (1:ℝ) else 0) - S.card / (m:ℝ))^2) =
      S.card * ((m:ℝ) - S.card) / m := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have expand (i : Fin m) :
      ((if i ∈ S then (1:ℝ) else 0) - S.card / (m:ℝ))^2 =
      (if i ∈ S then (1:ℝ) - 2*S.card / m else 0) + (S.card / (m:ℝ))^2 := by
    split <;> ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centered_bound {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) :
    (∑ i : Fin m, ((if i ∈ S then (1:ℝ) else 0) - S.card / (m:ℝ))^2) ≤
      (↑(m*m/4 : ℕ) : ℝ) / m := by
  have hs : S.card ≤ m := by simpa using S.card_le_univ
  have hx : S.card * (m - S.card) ≤ m*m/4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have he : m = S.card + (m-S.card) := by omega
    generalize hx : m-S.card = b at *
    have hi : (S.card:ℤ)*b*4 ≤ (m:ℤ)*m := by
      have hcast : (m:ℤ) = S.card + (b:ℤ) := by exact_mod_cast he
      rw [hcast]
      nlinarith [sq_nonneg ((S.card:ℤ) - b)]
    exact_mod_cast hi
  rw [projected_row hm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [Nat.cast_sub hs] using (show (↑(S.card*(m-S.card):ℕ):ℝ) ≤ ↑(m*m/4:ℕ) by exact_mod_cast hx)

theorem scaled_row {m r : ℕ} (hm : 1 < m) (S : Finset (Fin m))
    (a : Fin r → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∑ j, (a j)^2) + (((m:ℝ)*(m-1)) / ↑(m*m/4:ℕ)) *
    (∑ i : Fin m, ((if i ∈ S then (1:ℝ) else 0) - S.card / (m:ℝ))^2) ≤
      (r:ℝ)+m-1 := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have ht : 0 < m*m/4 := Nat.div_pos (by nlinarith) (by decide)
  have ht' : (0:ℝ) < ↑(m*m/4:ℕ) := by exact_mod_cast ht
  have hp : (∑ j, (a j)^2) ≤ (r:ℝ) := by
    calc
      _ ≤ ∑ _j : Fin r, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [ha i, sq_abs (a i), abs_nonneg (a i)]
      _ = _ := by simp
  rw [add_sub_assoc]
  refine add_le_add hp ?_
  apply le_trans (mul_le_mul_of_nonneg_left (centered_bound (by omega) S)
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) ht'.le))
  have hm0 : (0:ℝ) < m := by linarith
  apply le_of_eq
  field_simp

end PrimeWalk
#print axioms PrimeWalk.projected_row
#print axioms PrimeWalk.centered_bound
#print axioms PrimeWalk.scaled_row
