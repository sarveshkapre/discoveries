import A369819Formula
import RawSmallRows
import SmallR04
import SmallR05
import SmallR06
import SmallR07
import SmallR08
import SmallR09
import SmallR10
import SmallR11
import SmallR12
import SmallR13
import SmallR14
import SmallR15
import SmallR16
import SmallR17
import SmallR18
import SmallR19
import SmallR20
import SmallR21
import SmallR22
import SmallR23
import SmallR24
import SmallR25
import SmallR26
import SmallR27
import SmallR28
import SmallR29

open GreedyQuasipolynomial

namespace A369819

def initialValue : ℕ → ℤ
  | 1 => 6
  | 2 => 30
  | 3 => 124
  | 4 => 368
  | 5 => 926
  | 6 => 2214
  | 7 => 4181
  | 8 => 8043
  | 9 => 13818
  | 10 => 23614
  | _ => 0

def a369819Value (h : ℕ) : ℤ :=
  if h < 11 then initialValue h else quintic (h/30) (h%30)

set_option maxHeartbeats 5000000 in
/-- Exact formula for the literal seventh term, with zero counted as the first term. -/
theorem a369819_all_indices (h : ℕ) (hh : 1 ≤ h) :
    ((A369818.greedy h 7).getLastD 0 : ℤ) = a369819Value h := by
  rw [greedy_getLastD_eq h 6]
  by_cases hl : h < 30
  · interval_cases h
    · rw [exact_small_1]; decide
    · rw [exact_small_2]; decide
    · rw [exact_small_3]; decide
    · rw [exact_small_4]; decide
    · rw [exact_small_5]; decide
    · rw [exact_small_6]; decide
    · rw [exact_small_7]; decide
    · rw [exact_small_8]; decide
    · rw [exact_small_9]; decide
    · rw [exact_small_10]; decide
    · rw [exact_small_11]; decide
    · rw [exact_small_12]; decide
    · rw [exact_small_13]; decide
    · rw [exact_small_14]; decide
    · rw [exact_small_15]; decide
    · rw [exact_small_16]; decide
    · rw [exact_small_17]; decide
    · rw [exact_small_18]; decide
    · rw [exact_small_19]; decide
    · rw [exact_small_20]; decide
    · rw [exact_small_21]; decide
    · rw [exact_small_22]; decide
    · rw [exact_small_23]; decide
    · rw [exact_small_24]; decide
    · rw [exact_small_25]; decide
    · rw [exact_small_26]; decide
    · rw [exact_small_27]; decide
    · rw [exact_small_28]; decide
    · rw [exact_small_29]; decide
  · rw [sixth_formula h (by omega)]
    simp only [a369819Value, if_neg (show ¬ h < 11 by omega)]

end A369819

#print axioms A369819.a369819_all_indices
