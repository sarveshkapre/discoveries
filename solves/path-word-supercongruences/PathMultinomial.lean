import PathBinomial
import UnitCut

namespace PathWordArithmetic

open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

/-- The local multinomial weight of the two adjacent cuts. -/
def cutWeight (N a b : ℕ) : ℕ :=
  N.choose a * (N - a).choose b

theorem cutWeight_swap (N a b : ℕ) : cutWeight N a b = cutWeight N b a := by
  have ha := Nat.choose_mul (n := N) (s := a) (k := a+b) (Nat.le_add_right a b)
  have hb := Nat.choose_mul (n := N) (s := b) (k := a+b) (Nat.le_add_left b a)
  rw [Nat.add_sub_cancel_left] at ha
  rw [Nat.add_sub_cancel_right] at hb
  calc
    _ = N.choose (a+b) * (a+b).choose a := ha.symm
    _ = N.choose (a+b) * (a+b).choose b := by rw [Nat.choose_symm_add]
    _ = _ := hb

theorem choose_scaled_factor_of_dvd {a b i j k : ℕ} (hp5 : 5 ≤ p)
    (hi : p ^ i ∣ p * a) (hj : p ^ j ∣ p * b) (hk : p ^ k ∣ p * (a + b)) :
    ∃ g : ℚ,
      ((p * (a + b)).choose (p * a) : ℚ) = ((a + b).choose a : ℚ) * g ∧
      valGE p ((i : ℤ) + j + k) (g - 1) := by
  by_cases ha : a = 0
  · exact ⟨1, by simp [ha], by simpa using (valGE_zero p ((i : ℤ) + j + k))⟩
  by_cases hb : b = 0
  · exact ⟨1, by simp [hb], by simpa using (valGE_zero p ((i : ℤ) + j + k))⟩
  have hp := Fact.out (p := p.Prime)
  have ha' := (padicValNat_dvd_iff_le (mul_ne_zero hp.ne_zero ha)).1 hi
  have hb' := (padicValNat_dvd_iff_le (mul_ne_zero hp.ne_zero hb)).1 hj
  have hs := (padicValNat_dvd_iff_le (mul_ne_zero hp.ne_zero (by omega : a + b ≠ 0))).1 hk
  obtain ⟨g, hg, hv⟩ := choose_scaled_factor (p := p) hp5 a b
  exact ⟨g, hg, valGE_mono (by omega) hv⟩

theorem factor_mul_bound {s : ℤ} (hs : 0 ≤ s) {a b : ℚ}
    (ha : valGE p s (a-1)) (hb : valGE p s (b-1)) :
    valGE p s (a*b-1) := by
  rw [show a*b-1 = (a-1)+(b-1)+(a-1)*(b-1) by ring]
  exact valGE_add (valGE_add ha hb) (valGE_mono (by omega) (valGE_mul ha hb))

/-- The lower precision of the two cuts and the higher one control the ratio. -/
theorem scaled_cutWeight_factor {N a b s t : ℕ} (hp5 : 5 ≤ p)
    (hfit : a + b ≤ N) (horder : t ≤ s) (hN : p ^ s ∣ p * N)
    (ha : p ^ t ∣ p * a) (hb : p ^ s ∣ p * b) :
    ∃ g : ℚ, (cutWeight (p * N) (p * a) (p * b) : ℚ) = (cutWeight N a b : ℚ) * g ∧
      valGE p ((s : ℤ) + 2*t) (g - 1) := by
  have hdN : p * (N - b) = p * N - p * b := Nat.mul_sub_left_distrib p N b
  have hd : p ^ s ∣ p * (N-b) := by rw [hdN]; exact Nat.dvd_sub hN hb
  have hda : p ^ t ∣ p * (N-b-a) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.dvd_sub ((pow_dvd_pow p horder).trans hd) ha
  obtain ⟨g, hg, hv⟩ := choose_scaled_factor_of_dvd (p := p) hp5 hb hd
    (by rwa [Nat.add_sub_of_le (by omega : b ≤ N)])
  obtain ⟨f, hf, hw⟩ := choose_scaled_factor_of_dvd (p := p) hp5 ha hda
    (by rwa [Nat.add_sub_of_le (by omega : a ≤ N-b)])
  rw [Nat.add_sub_of_le (by omega : b ≤ N)] at hg
  rw [Nat.add_sub_of_le (by omega : a ≤ N-b)] at hf
  refine ⟨g*f, ?_, factor_mul_bound (by omega) (valGE_mono (by omega) hv) ?_⟩
  · rw [cutWeight_swap (p * N) (p * a) (p * b), cutWeight_swap N a b]
    simp only [cutWeight, Nat.cast_mul]
    rw [← hdN, hg, hf]
    ring
  · convert hw using 1
    ring

/-- An incident cut forces one factor of the valuation deficit at its vertex. -/
theorem cutWeight_incident_bound {N a b : ℕ} (hN : 0 < N) (ha : 0 < a) :
    valGE p (max 0 ((padicValNat p N : ℤ) - padicValNat p a)) (cutWeight N a b : ℚ) := by
  have h := choose_valuation_bound (p := p) hN ha
  have h' : valGE p 0 (((N-a).choose b : ℕ) : ℚ) := by
    right
    rw [padicValRat.of_nat]
    positivity
  simpa only [cutWeight, Nat.cast_mul, add_zero] using valGE_mul h h'

end PathWordArithmetic

#print axioms PathWordArithmetic.scaled_cutWeight_factor
#print axioms PathWordArithmetic.cutWeight_incident_bound
