import Variation.Payoff

/-!
# Many disjoint opportunities

Restrict each pair of marked sizes to [s,2s). The lower bound
is uniform in s, since every such interval has exactly s choices.
All thresholds are allowed, even negative thresholds after a shift.
-/

noncomputable section
namespace Variation
open Finset

private theorem restrict_grid {n m s : ℕ} (p : 2*s ≤ n) (q : 2*s ≤ m)
    (f : ℕ → ℕ → ℝ) (h : ∀ i j, 0 ≤ f i j) {c : ℝ}
    (g : ∀ i j, s ≤ i → s ≤ j → i < 2*s → j < 2*s → c ≤ f i j) :
    (s:ℝ)*(s*c) ≤ ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 m, f i j := by
  by_cases hs : s=0
  · simp only [hs,Nat.cast_zero,zero_mul]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _
  have a : Ico s (2*s) ⊆ Ico 1 n := Ico_subset_Ico (by omega) p
  have b : Ico s (2*s) ⊆ Ico 1 m := Ico_subset_Ico (by omega) q
  have e : (#(Ico s (2*s)):ℝ) = s := by rw [Nat.card_Ico,show 2*s-s=s by omega]
  have w : (s:ℝ)*(s*c) = ∑ _ ∈ Ico s (2*s), ∑ _ ∈ Ico s (2*s), c := by
    simp only [sum_const,nsmul_eq_mul,e]
  rw [w]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg a fun _ _ _ => sum_nonneg fun _ _ => h _ _)
  refine sum_le_sum fun i hi => le_trans ?_ (sum_le_sum_of_subset_of_nonneg b
    fun _ _ _ => h _ _)
  exact sum_le_sum fun j hj => g i j (mem_Ico.mp hi).1 (mem_Ico.mp hj).1
    (mem_Ico.mp hi).2 (mem_Ico.mp hj).2

theorem many {s K : ℕ} (hs : 0 < s) (hk : 0 < K) (k : ℕ)
    {n m : ℕ} (hn : 2*k*s < n) (hm : 2*k*s < m) (u : n ≤ K*s) (v : m ≤ K*s)
    (z : ℝ) :
    (1/((K:ℝ)*K))^k * max 0 ((k:ℝ)*r s s - z) ≤ excess n m z := by
  induction k generalizing n m z with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul]
    have pn : 0 < n := by omega
    have pm : 0 < m := by omega
    exact (pair.const pn pm _).ge.trans (pair.mono fun t a _ _ =>
      max_le_max le_rfl (sub_le_sub_right (R_nonneg t a) z))
  | succ k ih =>
    have c : 2*(k+1)*s = 2*k*s+2*s := by ring
    rw [c] at hn hm
    let d := (1/((K:ℝ)*K))^k * max 0 (((k+1:ℕ):ℝ)*r s s-z)
    have low : (s:ℝ)*(s*d) ≤ (n:ℝ)*(m*excess n m z) := by
      refine le_trans ?_ (uniform_strip n m z)
      refine restrict_grid (by omega) (by omega) _ ?_ ?_
      · exact fun i j => pair.nonneg fun _ _ _ _ =>
          pair.nonneg fun _ _ _ _ => le_max_left _ _
      intro i j hi hj ei ej
      have a := pay_once (n := n-i) (m := m-j) (hs.trans_le hi) (hs.trans_le hj)
        (r_mono hs hs hi hj) z
      refine le_trans ?_ a
      have w := ih (n := n-i) (m := m-j) (by omega) (by omega) (by omega) (by omega)
        (z-r s s)
      rw [show (k:ℝ)*r s s-(z-r s s) = ((k+1:ℕ):ℝ)*r s s-z by push_cast; ring] at w
      exact w
    have left : (n:ℝ) ≤ (K:ℝ)*s := by exact_mod_cast u
    have right : (m:ℝ) ≤ (K:ℝ)*s := by exact_mod_cast v
    have pos := excess_nonneg n m z
    have y := low.trans (mul_le_mul left
      (mul_le_mul_of_nonneg_right right pos) (by positivity) (by positivity))
    have w : d ≤ ((K:ℝ)*K)*excess n m z := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)*s)
      linarith only [y]
    rw [pow_succ', mul_assoc, one_div,inv_mul_eq_div,div_le_iff₀ (by positivity), mul_comm (excess _ _ _)]
    simpa only [d,one_div] using w

end Variation
