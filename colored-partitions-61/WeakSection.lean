module

public import Seeds

@[expose] public section

namespace BinaryDilation.WeakSection

open Polynomial Finset
open BinaryDilation.Basis
open BinaryPartitionCongruences (entry entry_dvd)

def weight (i : ℕ) : ℕ := (i-1)/2

structure Divisible (e : ℕ) (p : Poly) : Prop where
  zero : p.coeff 0 = 0
  one : p.eval 1 = 0
  coeff : ∀ j, 2 ≤ j → (2 : ℤ)^(e+weight j) ∣ p.coeff j

private theorem weight_bound {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    1 + weight j ≤ weight i + (2*j - (i+1)) := by
  unfold weight
  omega

private theorem weighted_entry_dvd (c : ℕ) {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (2 : ℤ)^(1+weight j) ∣
      (2 : ℤ)^weight i * (entry (2*c+i) (j+c) - entry (2*c+1) (j+c)) := by
  have hv : (2 : ℤ)^(2*j-(i+1)) ∣
      entry (2*c+i) (j+c) - entry (2*c+1) (j+c) := by
    apply dvd_sub
    · simpa only [show 2*(j+c)-(2*c+i+1) = 2*j-(i+1) by omega] using
        entry_dvd (2*c+i) (j+c)
    · exact (pow_dvd_pow _ (show 2*j-(i+1) ≤ 2*(j+c)-(2*c+1+1) by omega)).trans
        (entry_dvd _ _)
  apply (pow_dvd_pow _ (weight_bound hi hj)).trans
  rw [pow_add]
  exact mul_dvd_mul_left _ hv

private theorem A_coeff_diff (c : ℕ) {p : Poly} (h0 : p.coeff 0 = 0) (h1 : p.eval 1 = 0)
    (j : ℕ) :
    (A c p).coeff j = ∑ i ∈ p.support.filter (2 ≤ ·),
      p.coeff i * (entry (2*c+i) (j+c) - entry (2*c+1) (j+c)) := by
  have hs : ∑ i ∈ p.support, p.coeff i = 0 := by
    simpa [eval_eq_sum, Polynomial.sum] using h1
  symm
  rw [sum_filter]
  calc
    _ = ∑ i ∈ p.support,
        p.coeff i * (entry (2*c+i) (j+c) - entry (2*c+1) (j+c)) := by
      apply sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · have h : i = 0 ∨ i = 1 := by omega
        rcases h with rfl | rfl <;> simp [h0]
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero, A_coeff]

theorem propagate (c : ℕ) {e : ℕ} {p : Poly} (h : Divisible e p) :
    Divisible (e+1) (A c p) := by
  refine ⟨A_zero _ _ h.zero, (A_one _ _).trans h.one, ?_⟩
  intro j hj
  rw [A_coeff_diff c h.zero h.one]
  apply Finset.dvd_sum
  intro i hi
  have hi' := (mem_filter.mp hi).2
  obtain ⟨v,hv⟩ := h.coeff i hi'
  obtain ⟨z,hz⟩ := weighted_entry_dvd c hi' hj
  use v*z
  rw [hv, pow_add, show (e+1)+weight j = e+(1+weight j) by omega, pow_add]
  calc
    _ = (2 : ℤ)^e * v * ((2 : ℤ)^weight i *
        (entry (2*c+i) (j+c) - entry (2*c+1) (j+c))) := by ring
    _ = _ := by rw [hz]; ring

theorem all_coeff {e : ℕ} {p : Poly} (h : Divisible e p) (j : ℕ) :
    (2 : ℤ)^e ∣ p.coeff j := by
  have hg (i : ℕ) (hi : i ≠ 1) : (2 : ℤ)^e ∣ p.coeff i := by
    by_cases h0 : i = 0
    · simp [h0,h.zero]
    · exact (pow_dvd_pow _ (show e ≤ e+weight i by omega)).trans (h.coeff i (by omega))
  by_cases h1 : j = 1
  · subst j
    by_cases hs : 1 ∈ p.support
    · have he : ∑ i ∈ p.support, p.coeff i = 0 := by
        simpa [eval_eq_sum, Polynomial.sum] using h.one
      have hz := sum_erase_add _ (fun i => p.coeff i) hs
      have hd : (2 : ℤ)^e ∣ ∑ i ∈ p.support.erase 1, p.coeff i := by
        apply Finset.dvd_sum
        intro i hi
        exact hg i (mem_erase.mp hi).1
      rw [he] at hz
      rw [show p.coeff 1 = -(∑ i ∈ p.support.erase 1, p.coeff i) by omega]
      exact dvd_neg.mpr hd
    · simp [notMem_support_iff.mp hs]
  · exact hg j h1

noncomputable def colored (c : ℕ) : Series := B^c*Y^c

noncomputable def ccount (c n : ℕ) : ℤ := PowerSeries.coeff n (colored c)

noncomputable def initialDifference (c : ℕ) : Series :=
  evenPart^[2] (colored c) - colored c

theorem lifted {c e : ℕ} {p : Poly} (hp : Divisible e p)
    (hr : initialDifference c = colored c * atY p) (h : ℕ) :
    ∃ q : Poly, Divisible (e+h) q ∧
      evenPart^[h] (initialDifference c) = colored c * atY q := by
  induction h with
  | zero => exact ⟨p, hp, hr⟩
  | succ h ih =>
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨A c q, propagate c hq, ?_⟩
    rw [Function.iterate_succ_apply', he]
    exact A_semantics c q

theorem coefficients_lifted {c e : ℕ} {p : Poly} (hp : Divisible e p)
    (hr : initialDifference c = colored c * atY p) (h n : ℕ) :
    (2 : ℤ)^(e+h) ∣ ccount c (4*(2^h*n)) - ccount c (2^h*n) := by
  obtain ⟨q,hq,hqeq⟩ := lifted hp hr h
  obtain ⟨r,hr⟩ := (C_dvd_iff_dvd_coeff _ _).mpr (all_coeff hq)
  rw [hr, map_mul] at hqeq
  have hconstant : atY (C ((2 : ℤ)^(e+h))) = PowerSeries.C ((2 : ℤ)^(e+h)) := by
    change Polynomial.eval₂ PowerSeries.C Y (C ((2 : ℤ)^(e+h))) = _
    rw [eval₂_C]
  rw [hconstant, ← mul_assoc, mul_comm (colored c), mul_assoc] at hqeq
  have hh := congrArg (PowerSeries.coeff n) hqeq
  change PowerSeries.coeff n (evenPart^[h] (initialDifference c)) = _ at hh
  rw [evenPart_pow, initialDifference, map_sub, evenPart_pow, PowerSeries.coeff_C_mul] at hh
  exact ⟨_, hh⟩

end BinaryDilation.WeakSection
