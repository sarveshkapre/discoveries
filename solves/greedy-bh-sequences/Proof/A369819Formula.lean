import ExplicitValue
import FitRows
import ExactR00
import ExactR01
import ExactR02
import ExactR03
import ExactR04
import ExactR05
import ExactR06
import ExactR07
import ExactR08
import ExactR09
import ExactR10
import ExactR11
import ExactR12
import ExactR13
import ExactR14
import ExactR15
import ExactR16
import ExactR17
import ExactR18
import ExactR19
import ExactR20
import ExactR21
import ExactR22
import ExactR23
import ExactR24
import ExactR25
import ExactR26
import ExactR27
import ExactR28
import ExactR29

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
private theorem by_residue (n r : ℕ) (hn : 1 ≤ n) (hr : r < 30) :
    (g (parameter n r) 6 : ℤ) = value n r := by
  interval_cases r
  · exact exact_0 n hn
  · exact exact_1 n hn
  · exact exact_2 n hn
  · exact exact_3 n hn
  · exact exact_4 n hn
  · exact exact_5 n hn
  · exact exact_6 n hn
  · exact exact_7 n hn
  · exact exact_8 n hn
  · exact exact_9 n hn
  · exact exact_10 n hn
  · exact exact_11 n hn
  · exact exact_12 n hn
  · exact exact_13 n hn
  · exact exact_14 n hn
  · exact exact_15 n hn
  · exact exact_16 n hn
  · exact exact_17 n hn
  · exact exact_18 n hn
  · exact exact_19 n hn
  · exact exact_20 n hn
  · exact exact_21 n hn
  · exact exact_22 n hn
  · exact exact_23 n hn
  · exact exact_24 n hn
  · exact exact_25 n hn
  · exact exact_26 n hn
  · exact exact_27 n hn
  · exact exact_28 n hn
  · exact exact_29 n hn

/-- The exact 30-constituent formula for the sixth positive greedy term. -/
theorem sixth_formula (h : ℕ) (hh : 30 ≤ h) :
    (g h 6 : ℤ) = quintic (h/30) (h%30) := by
  have hn : 1 ≤ h/30 := by omega
  have hr : h%30 < 30 := Nat.mod_lt _ (by decide)
  have he : parameter (h/30) (h%30) = h := by dsimp [parameter]; omega
  have hs := (by_residue (h/30) (h%30) hn hr).trans (value_eq_quintic (fits_all (h/30) (h%30) hn hr))
  rwa [he] at hs

/-- The OEIS entry counts zero as the first term, so its seventh term is the sixth positive term. -/
theorem a369819_formula (h : ℕ) (hh : 30 ≤ h) :
    ((A369818.greedy h 7).getLastD 0 : ℤ) = quintic (h/30) (h%30) := by
  rw [greedy_getLastD_eq h 6]
  exact sixth_formula h hh

end A369819

#print axioms A369819.a369819_formula
