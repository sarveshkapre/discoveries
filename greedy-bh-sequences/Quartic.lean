module

public import ExactFormula
public import SmallCertificate
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

namespace A369818

/-- The sequence starts at one. Index 5 of the greedy list is the fifth positive term. -/
noncomputable def fifthPositive (h : ℕ) : ℕ := (greedy h 6).getD 5 0

open Polynomial

private noncomputable def quartic (b c d e : ℚ) : Polynomial ℚ :=
  C 432 * X^4 + C b * X^3 + C c * X^2 + C d * X + C e

private theorem quartic_degree (b c d e : ℚ) : (quartic b c d e).natDegree = 4 := by
  unfold quartic
  compute_degree!

private theorem quartic_leadingCoeff (b c d e : ℚ) :
    (quartic b c d e).leadingCoeff = 432 := by
  rw [Polynomial.leadingCoeff, quartic_degree]
  norm_num [quartic, coeff_add, coeff_C_mul, coeff_X_pow]

/-- The precise universally quantified statement from the catalog proposal. -/
theorem main : ∀ i ∈ ({1,2,3,5,6,10} : Finset ℕ),
    ∃ P : Polynomial ℚ, P.natDegree = 4 ∧ P.leadingCoeff = 432 ∧
      ∀ n : ℕ, (fifthPositive (6*n+i) : ℚ) = P.eval (n : ℚ) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨quartic 468 204 44 5, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+1 = 6*k+13 := by omega
      rw [hk, hh, fifthPositive, fifth_1]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_1, small_7]
  · refine ⟨quartic 720 492 158 20, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+2 = 6*k+14 := by omega
      rw [hk, hh, fifthPositive, fifth_2]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_2, small_8]
  · refine ⟨quartic 1116 1056 444 71, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+3 = 6*k+15 := by omega
      rw [hk, hh, fifthPositive, fifth_3]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_3, small_9]
  · refine ⟨quartic 1656 2376 1518 366, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+5 = 6*k+17 := by omega
      rw [hk, hh, fifthPositive, fifth_5]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_5, small_11]
  · refine ⟨quartic 1908 3180 2371 668, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 1 ≤ n
    · let k := n-1
      have hk : n = k+1 := by dsimp [k]; omega
      have hh : 6*(k+1)+6 = 6*k+12 := by omega
      rw [hk, hh, fifthPositive, fifth_0]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_6]
  · refine ⟨quartic 3096 8316 9928 4448, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 1 ≤ n
    · let k := n-1
      have hk : n = k+1 := by dsimp [k]; omega
      have hh : 6*(k+1)+10 = 6*k+16 := by omega
      rw [hk, hh, fifthPositive, fifth_4]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_10]

/-- The numerator in O'Bryant's published Conjecture 9. -/
def sourceNumerator (h : ℕ) : ℕ :=
  if h = 4 then 918 else
  2*h^4 + match h % 6 with
  | 0 => 5*h^3+8*h^2+7*h+6
  | 1 => 5*h^3+7*h^2+7*h+9
  | 2 => 4*h^3+10*h^2+6*h+4
  | 3 => 7*h^3+5*h^2+9*h+3
  | 4 => 6*h^3+6*h^2+8*h+8
  | _ => 6*h^3+6*h^2+8*h+6

/-- The exact six quasi-polynomials and their exceptional value, for every positive index. -/
theorem source_formula (h : ℕ) (hh : 1 ≤ h) :
    6*fifthPositive h = sourceNumerator h := by
  by_cases he : h < 12
  · interval_cases h <;> norm_num [fifthPositive, sourceNumerator,
      small_1,small_2,small_3,small_4,small_5,small_6,small_7,small_8,small_9,small_10,small_11]
  · let k := h/6-2
    have hsplit : h = 6*k+12+(h%6) := by dsimp [k]; omega
    have hcases : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr
    · have hk : h = 6*k+12 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_0]
      simp
      ring
    · have hk : h = 6*k+13 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_1]
      simp
      ring
    · have hk : h = 6*k+14 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_2]
      simp
      ring
    · have hk : h = 6*k+15 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_3]
      simp
      ring
    · have hk : h = 6*k+16 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_4]
      simp
      ring
    · have hk : h = 6*k+17 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_5]
      simp
      ring


/-- The exceptional h=4 term, outside the quartic progression starting at h=10. -/
theorem exceptional_four : fifthPositive 4 = 153 := by
  norm_num [fifthPositive, small_4]

end A369818

#print axioms A369818.main
#print axioms A369818.source_formula
#print axioms A369818.exceptional_four
