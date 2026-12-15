import PowerEntry

namespace CoverPowers

set_option maxHeartbeats 8000000 in
theorem low_cases (n : ℕ) (hn : 2 ≤ n) (ht : n < 10) :
    ∃ a : ℝ, Parameters n (exponent n) a := by
  interval_cases n
  · refine ⟨(1/2:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 2 (1/2) (1/1) (50/100) 1 1 <;> norm_num
  · refine ⟨(1/3:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 3 (1/3) (10/17) (52/100) 10 17 <;> norm_num
  · refine ⟨(1/5:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 4 (1/5) (5/12) (51/100) 5 12 <;> norm_num
  · refine ⟨(1/7:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 5 (1/7) (13/40) (53/100) 13 40 <;> norm_num
  · refine ⟨(1/9:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 6 (1/9) (4/15) (55/100) 4 15 <;> norm_num
  · refine ⟨(1/11:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 7 (1/11) (9/40) (58/100) 9 40 <;> norm_num
  · refine ⟨(1/13:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 8 (1/13) (1/5) (59/100) 1 5 <;> norm_num
  · refine ⟨(1/15:ℝ), ?_⟩
    norm_num only [Nat.cast_ofNat]
    apply small_entry 9 (1/15) (7/40) (62/100) 7 40 <;> norm_num
end CoverPowers
#print axioms CoverPowers.low_cases
