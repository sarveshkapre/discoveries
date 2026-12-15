import LinearExcess

/-! The small numerical inequalities in the hand count. -/
namespace BinaryMode

def mass (i j : Nat) : Nat :=
  (Nat.choose 5 i) * (Nat.choose 6 j) +
    (Nat.choose 6 i + if i = 1 then 7 else 0) * Nat.choose 3 j

set_option maxRecDepth 100000
theorem core_mass : mass 3 3 = 220 ∧
    ∀ i j : Fin 6, ((i.val+1, j.val+1) ≠ (3,3)) →
      mass (i.val+1) (j.val+1) ≤ 215 := by decide +kernel

def bin (n i : Nat) : ℚ := (Nat.choose n i : ℚ) * q ^ i

lemma inc (n j : Nat) (hn : n ≤ 49) (hj : j < n / 2) :
    bin n j ≤ bin n (j+1) := by
  have hq : 0 < q := by norm_num [q]
  have h' : j ≤ n := by omega
  have e : (Nat.choose n (j+1) : ℚ) * (j+1) = (Nat.choose n j : ℚ) * ((n-j : Nat) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have b : (j : ℚ)+1 ≤ ((n-j : Nat) : ℚ) * q := by
    rw [Nat.cast_sub h']
    have p : 2*(j:ℚ)+2 ≤ n := by exact_mod_cast (show 2*j+2 ≤ n by omega)
    have z : (n:ℚ) ≤ 49 := by exact_mod_cast hn
    unfold q
    linarith
  unfold bin
  rw [pow_succ]
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℚ)+1 by positivity)
  calc
    _ ≤ (Nat.choose n j : ℚ) * q^j * (((n-j : Nat):ℚ) * q) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = (Nat.choose n j : ℚ) * ((n-j : Nat):ℚ) * (q^j * q) := by ring
    _ = _ := by rw [← e]; ring

lemma rise {n i j : Nat} (hn : n ≤ 49) (h : i ≤ j) (hj : j ≤ n/2) :
    bin n i ≤ bin n j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (ih (by omega)) (inc n j hn (by omega))

lemma middle {n : Nat} (hn : n ≤ 49) (i : Nat) :
    bin n i ≤ bin n (n/2) := by
  by_cases h : i ≤ n/2
  · exact rise hn h le_rfl
  · have hq : 0 ≤ q := by norm_num [q]
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_middle i n)
      (pow_le_pow_of_le_one hq (by norm_num [q]) (by omega))
      (by positivity) (by positivity)

lemma values : Nat.choose 26 13 = 10400600 ∧ Nat.choose 49 24 = 63205303218876 ∧
    Nat.choose 49 23 = 58343356817424 := by
  rw [Nat.choose_eq_factorial_div_factorial (show 13 ≤ 26 by decide),
    Nat.choose_eq_factorial_div_factorial (show 24 ≤ 49 by decide),
    Nat.choose_eq_factorial_div_factorial (show 23 ≤ 49 by decide)]
  decide +kernel

/-- The last guard, including the single selected trailing a when present.
Here h denotes the total number of trailing a's. -/
theorem last_guard (h : Nat) (_hh : 7 ≤ h) :
    210 * bin 49 h + 10 * q * bin 49 (h-1) ≤ 220 * q * bin 49 24 := by
  have hq : 0 ≤ q := by norm_num [q]
  have ha : bin 49 (h-1) ≤ bin 49 24 := middle (n:=49) le_rfl _
  by_cases hj : h ≤ 24
  · have hb : bin 49 h ≤ bin 49 24 := middle (n:=49) le_rfl _
    have hc : bin 49 (h-1) ≤ bin 49 23 := rise le_rfl (by omega) (by decide)
    have a : 210 * bin 49 24 + 10 * q * bin 49 23 ≤ 220 * q * bin 49 24 := by
      norm_num [bin, values.2.1, values.2.2, q]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
      (mul_le_mul_of_nonneg_left hc (by positivity))) a
  · have hb : bin 49 h ≤ q * bin 49 24 := by
      unfold bin
      rw [← mul_assoc, mul_comm q, mul_assoc, ← pow_succ']
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_middle h 49)
        (pow_le_pow_of_le_one hq (by norm_num [q]) (by omega)) (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left ha hq]

theorem spare :
    215 * bin 26 13 * bin 49 24 ≤ M*q^44 ∧
    220 * q^7 * bin 26 13 * bin 49 24 = M*q^44 := by
  norm_num [bin, values.1, values.2.1, M, q]

#print axioms BinaryMode.core_mass
#print axioms BinaryMode.last_guard
#print axioms BinaryMode.spare
end BinaryMode
