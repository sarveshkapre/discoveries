module

public import A369819Formula
public import RawSmallRows
public import SmallR04
public import SmallR05
public import SmallR06
public import SmallR07
public import SmallR08
public import SmallR09
public import SmallR10
public import SmallR11
public import SmallR12
public import SmallR13
public import SmallR14
public import SmallR15
public import SmallR16
public import SmallR17
public import SmallR18
public import SmallR19
public import SmallR20
public import SmallR21
public import SmallR22
public import SmallR23
public import SmallR24
public import SmallR25
public import SmallR26
public import SmallR27
public import SmallR28
public import SmallR29

@[expose] public section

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
