module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

open scoped BigOperators
open OMA.S_oeis_a386251

namespace HohnA386251

def fourthMoment {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, (v i)^4

private theorem square_ge_one {x : ℤ} (hx : x ≠ 0) : 1 ≤ x^2 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h' : x ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -x - 1 by omega) (show 0 ≤ -x + 1 by omega)]
  · have h' : 1 ≤ x := by omega
    nlinarith [mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ x + 1 by omega)]

private theorem row_bound {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hs : x + y + z = 0) : 6 ≤ x^2 + y^2 + z^2 := by
  have hsx := square_ge_one hx
  have hsy := square_ge_one hy
  have hsz := square_ge_one hz
  have hlarge : x ≤ -2 ∨ 2 ≤ x ∨ y ≤ -2 ∨ 2 ≤ y ∨ z ≤ -2 ∨ 2 ≤ z := by omega
  rcases hlarge with h | h | h | h | h | h
  · nlinarith [mul_nonneg (show 0 ≤ -x - 2 by omega) (show 0 ≤ -x + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ x + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ -y - 2 by omega) (show 0 ≤ -y + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ y - 2 by omega) (show 0 ≤ y + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ -z - 2 by omega) (show 0 ≤ -z + 2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ z - 2 by omega) (show 0 ≤ z + 2 by omega)]

private theorem norm_bound {n : ℕ} {v : Fin n → ℤ} {l : ℕ}
    (h : Diagonal v l) : (n : ℤ) ≤ (l : ℤ)^2 := calc
  (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) := by simp
  _ ≤ normSq v := Finset.sum_le_sum fun i _ => square_ge_one (h.1 i)
  _ = (l : ℤ)^2 := h.2.2

private theorem lower_length {n L l : ℕ} {v : Fin n → ℤ}
    (hn : (n : ℤ) = (L : ℤ)^2 - 39) (hL : 234 < L)
    (h : Diagonal v l) : L ≤ l := by
  by_contra! hlt
  have hb := norm_bound h
  have hm : 0 ≤ ((L : ℤ) - 1 - l) * ((L : ℤ) - 1 + l) := by
    apply mul_nonneg <;> omega
  nlinarith

private theorem block_no_double {n : ℕ} {v w u : Fin n → ℤ} {L : ℕ}
    (hv : Diagonal v L) (hw : Diagonal w L) (hu : Diagonal u (2*L))
    (hs : ∀ i, v i + w i + u i = 0) : False := by
  have hnorm : ∑ i, ((v i - w i)^2) = 2 * normSq v + 2 * normSq w - normSq u := by
    have hs' : ∀ i, u i = -(v i + w i) := fun i => by linarith [hs i]
    calc
      ∑ i : Fin n, (v i - w i)^2 =
          ∑ i : Fin n, (2 * (v i)^2 + 2 * (w i)^2 - (u i)^2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hs']
            ring
      _ = _ := by simp only [normSq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                             Finset.mul_sum]
  have hz : ∑ i, ((v i - w i)^2) = 0 := by
    rw [hnorm, hv.2.2, hw.2.2, hu.2.2]
    push_cast
    ring
  have heq : ∀ i, v i = w i := by
    intro i
    have hzi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (v j - w j))).mp hz i (Finset.mem_univ i)
    nlinarith
  apply hu.2.1
  exact ⟨2, by decide, fun i => ⟨-v i, by linarith [hs i, heq i]⟩⟩

private theorem length_squares_bound {L a b c : ℤ} (ha₀ : L ≤ a) (hb₀ : L ≤ b)
    (hc₀ : L ≤ c) (ha : a < 2*L) (hb : b < 2*L) (hc : c < 2*L)
    (hs : a + b + c ≤ 4*L) :
    a^2 + b^2 + c^2 ≤ 6*L^2-L := by
  have ha' : (a-L)^2 ≤ (L-1)*(a-L) := by
    nlinarith [mul_nonneg (show 0 ≤ a-L by omega) (show 0 ≤ 2*L-1-a by omega)]
  have hb' : (b-L)^2 ≤ (L-1)*(b-L) := by
    nlinarith [mul_nonneg (show 0 ≤ b-L by omega) (show 0 ≤ 2*L-1-b by omega)]
  have hc' : (c-L)^2 ≤ (L-1)*(c-L) := by
    nlinarith [mul_nonneg (show 0 ≤ c-L by omega) (show 0 ≤ 2*L-1-c by omega)]
  have hm := mul_nonneg (show 0 ≤ 3*L-1 by omega) (show 0 ≤ 4*L-a-b-c by omega)
  nlinarith

theorem no_short_triangle {n L : ℕ} (hn : (n : ℤ) = (L : ℤ)^2 - 39) (hL : 234 < L)
    (v : Fin 3 → Fin n → ℤ) (l : Fin 3 → ℕ) (h : ClosedWalk v l)
    (hs : (∑ j, l j) ≤ 4 * L) : False := by
  simp only [Fin.sum_univ_three] at hs
  have hmin (j : Fin 3) : L ≤ l j := lower_length hn hL (h.1 j)
  have hrow (i : Fin n) : v 0 i + v 1 i + v 2 i = 0 := by
    simpa only [Fin.sum_univ_three] using h.2.1 i
  have hcase : l 0 = 2*L ∨ l 1 = 2*L ∨ l 2 = 2*L ∨
      (l 0 < 2*L ∧ l 1 < 2*L ∧ l 2 < 2*L) := by
    have := hmin 0
    have := hmin 1
    have := hmin 2
    omega
  rcases hcase with ha | hb | hc | ⟨ha, hb, hc⟩
  · have hb : l 1 = L := by have := hmin 1; have := hmin 2; omega
    have hc : l 2 = L := by have := hmin 1; have := hmin 2; omega
    apply block_no_double (hb ▸ h.1 1) (hc ▸ h.1 2) (ha ▸ h.1 0)
    intro i
    linarith [hrow i]
  · have ha : l 0 = L := by have := hmin 0; have := hmin 2; omega
    have hc : l 2 = L := by have := hmin 0; have := hmin 2; omega
    apply block_no_double (ha ▸ h.1 0) (hc ▸ h.1 2) (hb ▸ h.1 1)
    intro i
    linarith [hrow i]
  · have ha : l 0 = L := by have := hmin 0; have := hmin 1; omega
    have hb : l 1 = L := by have := hmin 0; have := hmin 1; omega
    exact block_no_double (ha ▸ h.1 0) (hb ▸ h.1 1) (hc ▸ h.1 2) hrow
  · have hsum : 6*(n : ℤ) ≤ normSq (v 0) + normSq (v 1) + normSq (v 2) := by
      calc
        6*(n : ℤ) = ∑ _ : Fin n, (6 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ i, ((v 0 i)^2 + (v 1 i)^2 + (v 2 i)^2) :=
          Finset.sum_le_sum fun i _ => row_bound ((h.1 0).1 i) ((h.1 1).1 i)
            ((h.1 2).1 i) (hrow i)
        _ = _ := by simp only [Finset.sum_add_distrib, normSq]
    rw [(h.1 0).2.2, (h.1 1).2.2, (h.1 2).2.2] at hsum
    have hbnd := length_squares_bound (L := (L : ℤ))
      (a := (l 0 : ℤ)) (b := (l 1 : ℤ)) (c := (l 2 : ℤ))
      (by exact_mod_cast hmin 0) (by exact_mod_cast hmin 1) (by exact_mod_cast hmin 2)
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
      (by exact_mod_cast hs)
    have hL' : (234 : ℤ) < L := by exact_mod_cast hL
    linarith

def seed (i : Fin 17) : Fin 4 → ℤ :=
  if i.val < 5 then ![2, -2, 1, -1]
  else if i.val < 13 then ![2, 1, -2, -1]
  else if i.val < 16 then ![1, 3, -1, -3]
  else ![1, -1, 4, -4]

def pad : Fin 4 → ℤ := ![1, 1, -1, -1]

def witness (t : ℕ) (j : Fin 4) : Fin (17+t) → ℤ :=
  Fin.addCases (fun i : Fin 17 => seed i j) (fun _ : Fin t => pad j)

private theorem seed_nonzero : ∀ j i, seed i j ≠ 0 := by decide

private theorem pad_nonzero : ∀ j, pad j ≠ 0 := by decide

private theorem seed_closed : ∀ i, (∑ j, seed i j) = 0 := by decide

private theorem pad_closed : (∑ j, pad j) = 0 := by decide

private theorem seed_sq : ∀ j, (∑ i, (seed i j)^2) = 56 := by decide

private theorem pad_sq : ∀ j, (pad j)^2 = 1 := by decide

def seedFourth (j : Fin 4) : ℤ := ∑ i, (seed i j)^4

private theorem seed_fourth_distinct : ∀ i j : Fin 4, i ≠ j → seedFourth i ≠ seedFourth j := by decide

private theorem pad_fourth : ∀ j, (pad j)^4 = 1 := by decide

private theorem pad_unit : ∀ j, pad j = 1 ∨ pad j = -1 := by decide

private theorem equal_moment_of_congruent {n : ℕ} {v w : Fin n → ℤ} (h : OMA.S_oeis_a386251.Congruent v w) :
    fourthMoment v = fourthMoment w := by
  obtain ⟨e, he⟩ := h
  apply Finset.sum_equiv e (by simp)
  intro i _
  have hp (a : ℤ) : |a|^4 = a^4 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha]
      ring
  rw [← hp (v i), ← hp (w (e i)), he i]

theorem witness_closed {t L : ℕ} (ht : 0 < t) (hs : (L : ℤ)^2 = 56 + t) :
    ClosedWalk (witness t) (fun _ => L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simpa [witness] using seed_nonzero j k
      · simpa [witness] using pad_nonzero j
    · rintro ⟨d, hd, hdiv⟩
      have h := hdiv (Fin.natAdd 17 (⟨0, ht⟩ : Fin t))
      simp only [witness, Fin.addCases_right] at h
      rcases pad_unit j with h1 | h1
      · have hh := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) (h1 ▸ h)
        omega
      · have hh := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) (Int.dvd_neg.mp (h1 ▸ h))
        omega
    · rw [normSq, Fin.sum_univ_add]
      simp only [witness, Fin.addCases_left, Fin.addCases_right, seed_sq, pad_sq,
                 Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      omega
  · intro i
    refine Fin.addCases (fun k => ?_) (fun _k => ?_) i
    · simpa [witness] using seed_closed k
    · simpa [witness] using pad_closed
  · intro j j' hne hcong
    have heq := equal_moment_of_congruent hcong
    unfold fourthMoment at heq
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at heq
    simp only [witness, Fin.addCases_left, Fin.addCases_right, pad_fourth,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at heq
    apply seed_fourth_distinct j j' hne
    unfold seedFourth
    omega

theorem infinite_counterexamples (L : ℕ) (hL : 234 < L) :
    ∃ n : ℕ, 6 ≤ n ∧ n = L^2 - 39 ∧
      (∃ (w : Fin 4 → Fin n → ℤ) (d : Fin 4 → ℕ), ClosedWalk w d ∧ (∑ j, d j) = 4 * L) ∧
      ∀ (v : Fin 3 → Fin n → ℤ) (l : Fin 3 → ℕ),
        ClosedWalk v l → 4 * L < ∑ j, l j := by
  let t := L^2 - 56
  have hL' : (234 : ℤ) < L := by exact_mod_cast hL
  have ht0 : 56 < L^2 := by
    have hmul := Nat.mul_le_mul (show 235 ≤ L by omega) (show 235 ≤ L by omega)
    norm_num at hmul
    unfold HPow.hPow
    change 56 < L ^ 2
    rw [pow_two]
    omega
  have ht : 0 < t := Nat.sub_pos_of_lt ht0
  have hs : (L : ℤ)^2 = 56 + t := by
    dsimp [t]
    rw [Int.natCast_sub (Nat.le_of_lt ht0)]
    push_cast
    ring
  have hn : ((17+t : ℕ) : ℤ) = (L : ℤ)^2 - 39 := by push_cast; linarith
  refine ⟨17+t, by omega, ?_, ⟨witness t, fun _ => L, witness_closed ht hs, by simp⟩, ?_⟩
  · exact_mod_cast (show ((17+t : ℕ) : ℤ) = ((L^2 - 39 : ℕ) : ℤ) by
      rw [Int.natCast_sub (by omega)]
      push_cast
      exact hn)
  · intro v l hw
    by_contra! hshort
    exact no_short_triangle hn hL v l hw hshort

theorem disproof : ¬ Conjecture := by
  intro h
  obtain ⟨n, hn, _, ⟨w, d, hw, hd⟩, hno⟩ := infinite_counterexamples 235 (by decide)
  obtain ⟨v, l, hv, hmin⟩ := h n hn
  exact (not_lt_of_ge (hd ▸ hmin 4 w d (by decide) hw)) (hno v l hv)

end HohnA386251

theorem OMA.disproof : ¬ (OMA.S_oeis_a386251.RegistryClaim) := by
  exact HohnA386251.disproof
