import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Factorial and carry estimates for the de Bruijn exponential transforms. -/

namespace DeBruijnTernary

open Finset
open scoped Nat

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The central multinomial coefficient `(3n)!/(n!)³`. -/
def central (n : ℕ) : ℕ := (3 * n).choose n * (2 * n).choose n

theorem central_pos (n : ℕ) : 0 < central n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem central_mul_factorial (n : ℕ) : central n * (n !) ^ 3 = (3 * n) ! := by
  have h₁ := Nat.add_choose_mul_factorial_mul_factorial (2 * n) n
  have h₂ := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [show 2 * n + n = 3 * n by omega, mul_right_comm] at h₁
  rw [show n + n = 2 * n by omega] at h₂
  unfold central
  calc
    _ = (3 * n).choose n * (n ! * ((2 * n).choose n * n ! * n !)) := by ring
    _ = _ := by rw [h₂, ← mul_assoc, h₁]

theorem central_valuation (n : ℕ) :
    padicValNat 3 (central n) = (Nat.digits 3 n).sum := by
  have h := congrArg (padicValNat 3) (central_mul_factorial n)
  rw [padicValNat.mul (central_pos n).ne' (pow_ne_zero _ (Nat.factorial_ne_zero n)),
    padicValNat.pow (n !) 3, padicValNat_factorial_mul n] at h
  have hleg := sub_one_mul_padicValNat_factorial (p := 3) n
  have hd := Nat.digit_sum_le 3 n
  omega

theorem central_valuation_pos {n : ℕ} (hn : 0 < n) : 0 < padicValNat 3 (central n) := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 hn.ne'
  have he := sub_one_mul_padicValNat_factorial (p := 3) n
  rw [central_valuation]
  omega

theorem factorial_valuation_le_sub_two {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 3 (n !) ≤ n - 2 := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n := n) (by omega)
  omega

/-- The contribution at one ternary place is the quotient of the sum of remainders. -/
theorem quotient_sum (s : Finset ι) (a : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, a i) / q =
      (∑ i ∈ s, a i / q) + (∑ i ∈ s, a i % q) / q := by
  have decomp : (∑ i ∈ s, a i) =
      (∑ i ∈ s, a i % q) + (∑ i ∈ s, a i / q) * q := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.mod_add_div' (a i) q).symm)
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [decomp, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hq), add_comm]

theorem remainder_sum_positive_quotient (s : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hdiv : q ∣ ∑ i ∈ s, a i)
    (h : ∃ i ∈ s, ¬q ∣ a i) : 0 < (∑ i ∈ s, a i % q) / q := by
  obtain ⟨i, hi, hai⟩ := h
  have hp : 0 < ∑ i ∈ s, a i % q :=
    (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hai)).trans_le
      (single_le_sum (fun j _ => Nat.zero_le (a j % q)) hi)
  have hrem (u : Finset ι) : (∑ j ∈ u, a j % q) % q = (∑ j ∈ u, a j) % q := by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp only [sum_cons]
      calc
        _ = (a i % q + (∑ j ∈ s, a j % q) % q) % q := by rw [Nat.add_mod_mod]
        _ = _ := by rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]
  have he := Nat.mod_add_div (∑ j ∈ s, a j % q) q
  rw [hrem s, Nat.mod_eq_zero_of_dvd hdiv, zero_add] at he
  by_contra! hzero
  simp [Nat.eq_zero_of_le_zero hzero] at he
  omega

/-- The excess of the sum of digit sums counts each carry twice. -/
theorem digit_sum_carry (s : Finset ι) (a : ι → ℕ) {b : ℕ}
    (hb : Nat.log 3 (∑ i ∈ s, a i) < b) :
    (∑ i ∈ s, (Nat.digits 3 (a i)).sum) =
      (Nat.digits 3 (∑ i ∈ s, a i)).sum +
        2 * ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
  have hlocal : ∀ i ∈ s, 2 * padicValNat 3 ((a i) !) + (Nat.digits 3 (a i)).sum = a i := by
    intro i hi
    have hn := sub_one_mul_padicValNat_factorial (p := 3) (a i)
    have hd := Nat.digit_sum_le 3 (a i)
    omega
  have hs : 2 * (∑ i ∈ s, padicValNat 3 ((a i) !)) +
      (∑ i ∈ s, (Nat.digits 3 (a i)).sum) = ∑ i ∈ s, a i := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl hlocal
  have hd := Nat.digit_sum_le 3 (∑ i ∈ s, a i)
  have htotal := sub_one_mul_padicValNat_factorial (p := 3) (∑ i ∈ s, a i)
  have hbalance : padicValNat 3 ((∑ i ∈ s, a i) !) =
      (∑ i ∈ s, padicValNat 3 ((a i) !)) +
        ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
    rw [padicValNat_factorial hb]
    conv_lhs => arg 2; ext k; rw [quotient_sum]
    rw [sum_add_distrib, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact (padicValNat_factorial
      ((Nat.log_mono_right (single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) hi)).trans_lt hb)).symm
  have htotal' : 2 * padicValNat 3 ((∑ i ∈ s, a i) !) +
      (Nat.digits 3 (∑ i ∈ s, a i)).sum = ∑ i ∈ s, a i := by omega
  rw [hbalance, Nat.mul_add, add_assoc] at htotal'
  rw [add_comm (2 * ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k)] at htotal'
  exact Nat.add_left_cancel (hs.trans htotal'.symm)

/-- A smallest valuation forces a carry at every active place. -/
theorem central_valuation_sum_bound (s : Finset ι) (a : ι → ℕ) {r t : ℕ}
    (hdiv : 3 ^ r ∣ ∑ i ∈ s, a i) (hpos : 0 < ∑ i ∈ s, a i)
    (hmin : ∃ i ∈ s, a i ≠ 0 ∧ padicValNat 3 (a i) = t) :
    1 + 2 * (r - t) ≤ ∑ i ∈ s, padicValNat 3 (central (a i)) := by
  let b := max (r + 1) (Nat.log 3 (∑ i ∈ s, a i) + 1)
  have hb : Nat.log 3 (∑ i ∈ s, a i) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hc := digit_sum_carry s a hb
  have hds : 1 ≤ (Nat.digits 3 (∑ i ∈ s, a i)).sum := by
    rw [← central_valuation]
    exact Nat.succ_le_of_lt (central_valuation_pos hpos)
  have hsubset : Ico (t + 1) (r + 1) ⊆ Ico 1 b := by
    intro j hj
    rw [mem_Ico] at hj ⊢
    exact ⟨by omega, hj.2.trans_le (le_max_left _ _)⟩
  have hcarry : r - t ≤ ∑ k ∈ Ico 1 b, (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
    calc
      r - t = ∑ k ∈ Ico (t + 1) (r + 1), (1 : ℕ) := by simp [Nat.card_Ico]
      _ ≤ ∑ k ∈ Ico (t + 1) (r + 1), (∑ i ∈ s, a i % 3 ^ k) / 3 ^ k := by
        apply sum_le_sum
        intro k hk
        rw [mem_Ico] at hk
        obtain ⟨i, hi, hia, hit⟩ := hmin
        refine remainder_sum_positive_quotient s a
          ((pow_dvd_pow 3 (by omega : k ≤ r)).trans hdiv) ⟨i, hi, ?_⟩
        intro hd
        have hle := (padicValNat_dvd_iff_le (p := 3) hia).1 hd
        omega
      _ ≤ _ := sum_le_sum_of_subset hsubset
  simp only [central_valuation]
  omega


/-- If the sum has a higher valuation, the smallest valuation occurs twice. -/
theorem exists_second_minimum (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0)
    (hmin : ∀ j ∈ s, padicValNat 3 (a i) ≤ padicValNat 3 (a j))
    (hdiv : 3^(padicValNat 3 (a i) + 1) ∣ ∑ j ∈ s, a j) :
    ∃ j ∈ s, j ≠ i ∧ padicValNat 3 (a j) = padicValNat 3 (a i) := by
  classical
  by_contra! h
  have hd : 3^(padicValNat 3 (a i) + 1) ∣ ∑ j ∈ s.erase i, a j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    exact (padicValNat_dvd_iff_le (hn j hj')).2
      (by have := hmin j hj'; have := h j hj' hne; omega)
  rw [← sum_erase_add _ _ hi] at hdiv
  have hdi := (Nat.dvd_add_iff_right hd).2 hdiv
  have := (padicValNat_dvd_iff_le (hn i hi)).1 hdi
  omega

/-- The part sizes supply at least two copies of the largest deficit. -/
theorem deficit_sum_bound (s : Finset ι) (a : ι → ℕ) {i : ι} (hi : i ∈ s)
    (hn : ∀ j ∈ s, a j ≠ 0) (r : ℕ)
    (hlt : ∀ j ∈ s, padicValNat 3 (a j) < r)
    (hmin : ∀ j ∈ s, padicValNat 3 (a i) ≤ padicValNat 3 (a j))
    (hdiv : 3^r ∣ ∑ j ∈ s, a j) :
    2 * (r - padicValNat 3 (a i)) + s.card - 2 ≤
      ∑ j ∈ s, (r - padicValNat 3 (a j)) := by
  classical
  obtain ⟨j, hj, hne, hje⟩ := exists_second_minimum s a hi hn hmin
    ((pow_dvd_pow 3 (by have := hlt i hi; omega)).trans hdiv)
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨hne, hj⟩
  let f : ι → ℕ := fun j => r - padicValNat 3 (a j)
  have hl : ∀ k ∈ (s.erase i).erase j, 1 ≤ f k := by
    intro k hk
    have := hlt k (mem_of_mem_erase (mem_of_mem_erase hk))
    dsimp [f]
    omega
  have hsum : ((s.erase i).erase j).card ≤ ∑ k ∈ (s.erase i).erase j, f k := by
    simpa using sum_le_sum hl
  rw [card_erase_of_mem hji, card_erase_of_mem hi] at hsum
  change _ ≤ ∑ k ∈ s, f k
  rw [← sum_erase_add s f hi, ← sum_erase_add (s.erase i) f hji]
  dsimp [f] at *
  omega

end DeBruijnTernary
