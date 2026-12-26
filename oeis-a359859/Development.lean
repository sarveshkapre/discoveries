module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

namespace Shannon

open OMA.S_oeis_a359859
open scoped BigOperators

def widest {n : ℕ} (i : Fin n) : ℕ := max i.val (n - 1 - i.val)

private lemma horizontal_le {n : ℕ} (i j : Fin n) : horizontal i j ≤ widest i := by
  have hi := i.isLt
  have hj := j.isLt
  unfold horizontal widest
  omega

private lemma horizontal_eq_zero {n : ℕ} {i j : Fin n} : horizontal i j = 0 ↔ i = j := by
  constructor
  · intro h
    apply Fin.eq_of_val_eq
    unfold horizontal at h
    omega
  · rintro rfl
    simp [horizontal]

private lemma horizontal_exists {n : ℕ} (i : Fin n) {d : ℕ} (h : d ≤ widest i) :
    ∃ j : Fin n, horizontal i j = d := by
  have hi := i.isLt
  by_cases hl : d ≤ i.val
  · refine ⟨⟨i.val - d, by omega⟩, ?_⟩
    simp only [horizontal]
    omega
  · have hr : i.val + d < n := by unfold widest at h; omega
    refine ⟨⟨i.val + d, hr⟩, ?_⟩
    simp only [horizontal]
    omega

def flat (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).image (fun d => d^2)
def other (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).image (fun d => d^2 + 1)

private lemma radii_union {n : ℕ} (c : Center n) (hm : 1 ≤ widest c.2) :
    centerRadii c = flat (widest c.2) ∪ other (widest c.2) := by
  ext r
  simp only [centerRadii, flat, other, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true, Finset.mem_Icc]
  constructor
  · rintro ⟨p,hpc,rfl⟩
    have hmax := horizontal_le c.2 p.2
    by_cases hy : c.1 = p.1
    · left
      have hz : horizontal c.2 p.2 ≠ 0 := by
        intro h
        have hx := horizontal_eq_zero.mp h
        exact hpc (Prod.ext hy.symm hx.symm)
      exact ⟨_,⟨by omega,hmax⟩,by simp [squaredRadius, hy]⟩
    · by_cases hz : horizontal c.2 p.2 = 0
      · exact Or.inl ⟨1,⟨by omega,hm⟩,by simp [squaredRadius,hy,hz]⟩
      · exact Or.inr ⟨_,⟨by omega,hmax⟩,by simp [squaredRadius,hy]⟩
  · rintro (⟨d,⟨hd,hdm⟩,rfl⟩ | ⟨d,⟨_,hdm⟩,rfl⟩)
    · obtain ⟨j,hj⟩ := horizontal_exists c.2 hdm
      refine ⟨(c.1,j),?_ , by simp [squaredRadius,hj]⟩
      intro h
      have h' : j = c.2 := congrArg Prod.snd h
      rw [h', (horizontal_eq_zero).mpr rfl] at hj
      omega
    · obtain ⟨j,hj⟩ := horizontal_exists c.2 hdm
      have hflip : (!c.1) ≠ c.1 := by cases c.1 <;> decide
      refine ⟨(!c.1,j),?_ , by simp [squaredRadius,hj,Ne.symm hflip]⟩
      exact fun h => hflip (congrArg Prod.fst h)

private lemma square_injective : Function.Injective (fun d : ℕ => d^2) := by
  intro a b h
  exact (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)) h

private lemma square_ne_succ_square (a b : ℕ) (hb : 1 ≤ b) : a^2 ≠ b^2 + 1 := by
  intro h
  by_cases hab : a ≤ b
  · have he := Nat.pow_le_pow_left hab 2
    omega
  · have he := Nat.pow_le_pow_left (show b+1 ≤ a by omega) 2
    nlinarith

private lemma card_radii {n : ℕ} (c : Center n) (hn : 2 ≤ n) :
    (centerRadii c).card = 2 * widest c.2 := by
  have hm : 1 ≤ widest c.2 := by
    have hc := c.2.isLt
    unfold widest
    omega
  rw [radii_union c hm]
  have hd : Disjoint (flat (widest c.2)) (other (widest c.2)) := by
    apply Finset.disjoint_left.mpr
    intro r hflat hother
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hflat
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hother
    exact square_ne_succ_square a b (Finset.mem_Icc.mp hb).1 (ha.trans hb'.symm)
  rw [Finset.card_union_of_disjoint hd, flat, other,
    Finset.card_image_of_injective _ square_injective,
    Finset.card_image_of_injective _ (fun a b h => square_injective (Nat.add_right_cancel h)),
    Nat.card_Icc]
  omega

def widestSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), max i (n-i)

private lemma widestSum_step (n : ℕ) : widestSum (n+2) = widestSum n + 3*n + 5 := by
  unfold widestSum
  rw [show n+2+1 = (n+2)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
  have transformed : ∀ i ∈ Finset.range (n+1),
      max (i+1) (n+2-(i+1)) = max i (n-i) + 1 := by
    intro i hi
    have h := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl transformed, Finset.sum_add_distrib]
  simp
  omega

private lemma formula_step (n : ℕ) : a001859 (n+2) = a001859 n + 3*n + 5 := by
  unfold a001859
  have h₁ : (n+2)*(n+2+1) = n*(n+1)+2*(2*n+3) := by ring
  have h₂ : (n+2+1)^2 = (n+1)^2+4*(n+2) := by ring
  rw [h₁, h₂]
  omega

private lemma sum_eq_formula (n : ℕ) : widestSum n = a001859 n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ => rw [widestSum_step,formula_step,ih]

theorem corrected (n : ℕ) (hn : 2 ≤ n) : (circles n).card = 4 * a001859 (n-1) := by
  rw [circles, Finset.card_sigma]
  simp_rw [card_radii _ hn]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [show ∑ i : Fin n, 2 * widest i = 2 * widestSum (n-1) by
    unfold widestSum widest
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * max i (n-1-i))]
    simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]]
  rw [sum_eq_formula]
  ring

theorem single_column : (circles 1).card = 2 := by decide

theorem disproof : ¬ Conjecture := by
  intro h
  have atOne := h 1 (by decide)
  rw [single_column] at atOne
  contradiction

end Shannon

theorem OMA.disproof : ¬ (OMA.S_oeis_a359859.RegistryClaim) := Shannon.disproof
