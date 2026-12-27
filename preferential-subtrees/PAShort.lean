module

public import PAMoment

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- The first r indices majorize every translated interval of r indices. -/
lemma segment (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (r : ℕ)
    (h : ∀ i j, p i → p j → i < j+r) :
    (∑ i ∈ range n, if p i then b i else 0) ≤ 2 * √(r:ℝ) := by
  rw [← sum_filter]
  let s := (range n).filter p
  by_cases hn : s.Nonempty
  · let l := s.min' hn
    have hl : p l := (mem_filter.mp (s.min'_mem hn)).2
    have hm (i) (hi : i ∈ s) : l ≤ i := s.min'_le i hi
    have hi : s ⊆ (range r).image (fun u => l+u) := by
      intro i hi
      have h₁ := h i l (mem_filter.mp hi).2 hl
      have h₂ := hm i hi
      exact mem_image.mpr ⟨i-l, mem_range.mpr (by omega), by omega⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => (bp i).le)) ?_
    rw [sum_image (by intro x _ y _ he; exact Nat.add_left_cancel he)]
    exact le_trans (sum_le_sum fun i _ => b_anti (Nat.le_add_left i l)) (b_sum_le r)
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hn
    change ∑ i ∈ s, b i ≤ _
    rw [he,sum_empty]; positivity

def near (D y : ℝ) (n i : ℕ) : Prop := |((i:ℝ)+1)/((n:ℝ)+1) - y| < 1/D

open Classical in
theorem short_sum {D B : ℝ} {n : ℕ} (y : ℝ) (hB : 1 ≤ B)
    (hD : 16*B^4 ≤ D) (hm : D ≤ (n:ℝ)+1) :
    (∑ i ∈ range n, if near D y n i then b i else 0) * B^2 ≤
      2 * b n * ((n:ℝ)+1) := by
  have bp' : 0 < B := by linarith
  have dpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  let m := (n:ℝ)+1
  have mp : 0 < m := by unfold m; positivity
  let r := ⌊2*m/D⌋₊+1
  have hr : 2*m/D < (r:ℝ) := by simpa [r] using Nat.lt_floor_add_one (2*m/D)
  have hr' : (r:ℝ) ≤ 3*m/D := by
    have u := Nat.floor_le (show 0 ≤ 2*m/D by positivity)
    unfold r
    push_cast
    have : 1 ≤ m/D := (one_le_div dpos).mpr hm
    simp only [mul_div_assoc] at u ⊢
    linarith
  have h (i j : ℕ) (hi : near D y n i) (hj : near D y n j) : i < j+r := by
    have v : ((i:ℝ)+1)/m - ((j:ℝ)+1)/m < 2/D := by
      unfold near at hi hj
      change ((i:ℝ)+1)/((n:ℝ)+1) - ((j:ℝ)+1)/((n:ℝ)+1) < 2/D
      rw [show (2:ℝ)/D = 1/D + 1/D by ring]
      linarith [(abs_lt.mp hi).2,(abs_lt.mp hj).1]
    rw [← sub_div, div_lt_iff₀ mp,div_mul_eq_mul_div] at v
    have : (i:ℝ) < j + (r:ℝ) := by linarith
    exact_mod_cast this
  refine le_trans (mul_le_mul_of_nonneg_right (segment n (near D y n) r h)
    (sq_nonneg B)) ?_
  have e : 2 * √(r:ℝ) * B^2 ≤ √m := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    have u := (le_div_iff₀ dpos).mp hr'
    have v := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) r)
    nlinarith only [u,v,mp]
  apply le_trans e
  have a := mul_le_mul_of_nonneg_right (b_sqrt n).2 (sqrt_nonneg m)
  change 1 * √m ≤ 2*b n * √m * √m at a
  rw [one_mul,mul_assoc, Real.mul_self_sqrt mp.le] at a
  exact a
end PA
