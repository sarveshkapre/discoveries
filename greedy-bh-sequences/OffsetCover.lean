module

public import OffsetCoverFirst

@[expose] public section

namespace A369818

set_option maxHeartbeats 9000000 in
theorem cover_3_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 3))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 3))
    (_hc : u = (6 * n + 3) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) - 1 ∨ u = (3 * n + 2) - 1 ∧ j < (6 * n + 3) + 1 - (3 * n + 2)) :
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (3 * n + 2)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 2)) (u - (3 * n + 0)) (j - (9 * n + 6)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 1)) (u - (9 * n + 4)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 5)) (u - (0 * n + 0)) (j - (0 * n - 1)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 5)) (u - (0 * n - 1)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 4)) (u - (6 * n + 3)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 4)) (u - (6 * n + 2)) (j - (6 * n + 4)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : 0 ≤ j - (0 * n - 1) := by omega
        have s3 : j - (3 * n + 2) ≤ 0 := by omega
        have s4 : j - (3 * n + 3) ≤ 0 := by omega
        have s5 : j - (6 * n + 3) ≤ 0 := by omega
        have s6 : j - (6 * n + 4) ≤ 0 := by omega
        have s7 : j - (6 * n + 5) ≤ 0 := by omega
        have s8 : j - (9 * n + 6) ≤ 0 := by omega
        have s9 : 0 ≤ u - (0 * n + 0) := by omega
        have s10 : 0 ≤ u - (0 * n - 1) := by omega
        have s11 : u - (3 * n + 0) ≤ 0 := by omega
        have s12 : u - (3 * n + 1) ≤ 0 := by omega
        have s13 : u - (6 * n + 2) ≤ 0 := by omega
        have s14 : u - (6 * n + 3) ≤ 0 := by omega
        have s15 : u - (9 * n + 4) ≤ 0 := by omega
        have s16 : 0 ≤ v - (0 * n + 0) := by omega
        have s17 : 0 ≤ v - (0 * n - 1) := by omega
        have s18 : v - (3 * n + 1) ≤ 0 := by omega
        have s19 : v - (3 * n + 2) ≤ 0 := by omega
        have s20 : v - (6 * n + 4) ≤ 0 := by omega
        have s21 : v - (6 * n + 5) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 2) ≤ 0 := by omega
          have s4 : j - (3 * n + 3) ≤ 0 := by omega
          have s5 : j - (6 * n + 3) ≤ 0 := by omega
          have s6 : j - (6 * n + 4) ≤ 0 := by omega
          have s7 : j - (6 * n + 5) ≤ 0 := by omega
          have s8 : j - (9 * n + 6) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 0) ≤ 0 := by omega
          have s12 : u - (3 * n + 1) ≤ 0 := by omega
          have s13 : u - (6 * n + 2) ≤ 0 := by omega
          have s14 : u - (6 * n + 3) ≤ 0 := by omega
          have s15 : u - (9 * n + 4) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 1) ≤ 0 := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_2 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : 0 ≤ j - (3 * n + 2) := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 0) ≤ 0 := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_3 : j < (6 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 2) := by omega
              have s4 : 0 ≤ j - (3 * n + 3) := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 0) ≤ 0 := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 2) := by omega
              have s4 : 0 ≤ j - (3 * n + 3) := by omega
              have s5 : 0 ≤ j - (6 * n + 3) := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 0) ≤ 0 := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
    · by_cases H_1_1 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 2) ≤ 0 := by omega
          have s4 : j - (3 * n + 3) ≤ 0 := by omega
          have s5 : j - (6 * n + 3) ≤ 0 := by omega
          have s6 : j - (6 * n + 4) ≤ 0 := by omega
          have s7 : j - (6 * n + 5) ≤ 0 := by omega
          have s8 : j - (9 * n + 6) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : 0 ≤ u - (3 * n + 0) := by omega
          have s12 : u - (3 * n + 1) ≤ 0 := by omega
          have s13 : u - (6 * n + 2) ≤ 0 := by omega
          have s14 : u - (6 * n + 3) ≤ 0 := by omega
          have s15 : u - (9 * n + 4) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 1) ≤ 0 := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 0) := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 2) := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : 0 ≤ j - (6 * n + 3) := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_2 : u < (6 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 0) := by omega
            have s12 : 0 ≤ u - (3 * n + 1) := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : 0 ≤ u - (3 * n + 1) := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : 0 ≤ j - (6 * n + 3) := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_3 : u < (6 * n + 3)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : 0 ≤ u - (3 * n + 1) := by omega
              have s13 : 0 ≤ u - (6 * n + 2) := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : 0 ≤ j - (6 * n + 3) := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : 0 ≤ u - (3 * n + 1) := by omega
              have s13 : 0 ≤ u - (6 * n + 2) := by omega
              have s14 : 0 ≤ u - (6 * n + 3) := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : 0 ≤ u - (6 * n + 3) := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : 0 ≤ u - (6 * n + 3) := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : 0 ≤ u - (6 * n + 3) := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : 0 ≤ j - (6 * n + 3) := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : 0 ≤ u - (6 * n + 3) := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
  · by_cases H_0_1 : v < (3 * n + 2)
    · by_cases H_1_0 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 2) ≤ 0 := by omega
          have s4 : j - (3 * n + 3) ≤ 0 := by omega
          have s5 : j - (6 * n + 3) ≤ 0 := by omega
          have s6 : j - (6 * n + 4) ≤ 0 := by omega
          have s7 : j - (6 * n + 5) ≤ 0 := by omega
          have s8 : j - (9 * n + 6) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 0) ≤ 0 := by omega
          have s12 : u - (3 * n + 1) ≤ 0 := by omega
          have s13 : u - (6 * n + 2) ≤ 0 := by omega
          have s14 : u - (6 * n + 3) ≤ 0 := by omega
          have s15 : u - (9 * n + 4) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 1) := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 0) ≤ 0 := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 2) := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 0) ≤ 0 := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 0) ≤ 0 := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : 0 ≤ j - (6 * n + 3) := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 0) ≤ 0 := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 0) := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : u - (3 * n + 1) ≤ 0 := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : 0 ≤ j - (6 * n + 3) := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : u - (3 * n + 1) ≤ 0 := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_2 : u < (6 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : 0 ≤ u - (3 * n + 1) := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : u - (6 * n + 2) ≤ 0 := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : 0 ≤ j - (6 * n + 3) := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : u - (6 * n + 2) ≤ 0 := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 2) ≤ 0 := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : j - (3 * n + 3) ≤ 0 := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : j - (6 * n + 3) ≤ 0 := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : u - (6 * n + 3) ≤ 0 := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : 0 ≤ j - (6 * n + 3) := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : u - (6 * n + 3) ≤ 0 := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : 0 ≤ u - (6 * n + 3) := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 2) ≤ 0 := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : 0 ≤ u - (6 * n + 3) := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : j - (3 * n + 3) ≤ 0 := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : 0 ≤ u - (6 * n + 3) := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : j - (6 * n + 3) ≤ 0 := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : 0 ≤ u - (6 * n + 3) := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : 0 ≤ j - (6 * n + 3) := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : 0 ≤ u - (6 * n + 3) := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
    · by_cases H_1_0 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 2) ≤ 0 := by omega
          have s4 : j - (3 * n + 3) ≤ 0 := by omega
          have s5 : j - (6 * n + 3) ≤ 0 := by omega
          have s6 : j - (6 * n + 4) ≤ 0 := by omega
          have s7 : j - (6 * n + 5) ≤ 0 := by omega
          have s8 : j - (9 * n + 6) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 0) ≤ 0 := by omega
          have s12 : u - (3 * n + 1) ≤ 0 := by omega
          have s13 : u - (6 * n + 2) ≤ 0 := by omega
          have s14 : u - (6 * n + 3) ≤ 0 := by omega
          have s15 : u - (9 * n + 4) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 1) := by omega
          have s19 : 0 ≤ v - (3 * n + 2) := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 0) ≤ 0 := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : 0 ≤ v - (3 * n + 2) := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 2) := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 0) ≤ 0 := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 0) ≤ 0 := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : 0 ≤ j - (3 * n + 3) := by omega
                have s5 : 0 ≤ j - (6 * n + 3) := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 0) ≤ 0 := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 2) ≤ 0 := by omega
            have s4 : j - (3 * n + 3) ≤ 0 := by omega
            have s5 : j - (6 * n + 3) ≤ 0 := by omega
            have s6 : j - (6 * n + 4) ≤ 0 := by omega
            have s7 : j - (6 * n + 5) ≤ 0 := by omega
            have s8 : j - (9 * n + 6) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 0) := by omega
            have s12 : u - (3 * n + 1) ≤ 0 := by omega
            have s13 : u - (6 * n + 2) ≤ 0 := by omega
            have s14 : u - (6 * n + 3) ≤ 0 := by omega
            have s15 : u - (9 * n + 4) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : 0 ≤ v - (3 * n + 2) := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : u - (3 * n + 1) ≤ 0 := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 2) := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : u - (3 * n + 1) ≤ 0 := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : u - (3 * n + 1) ≤ 0 := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : 0 ≤ j - (3 * n + 3) := by omega
                  have s5 : 0 ≤ j - (6 * n + 3) := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : u - (3 * n + 1) ≤ 0 := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_2 : u < (6 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 2) ≤ 0 := by omega
              have s4 : j - (3 * n + 3) ≤ 0 := by omega
              have s5 : j - (6 * n + 3) ≤ 0 := by omega
              have s6 : j - (6 * n + 4) ≤ 0 := by omega
              have s7 : j - (6 * n + 5) ≤ 0 := by omega
              have s8 : j - (9 * n + 6) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 0) := by omega
              have s12 : 0 ≤ u - (3 * n + 1) := by omega
              have s13 : u - (6 * n + 2) ≤ 0 := by omega
              have s14 : u - (6 * n + 3) ≤ 0 := by omega
              have s15 : u - (9 * n + 4) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : u - (6 * n + 2) ≤ 0 := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 2) := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : u - (6 * n + 2) ≤ 0 := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : u - (6 * n + 2) ≤ 0 := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : 0 ≤ j - (3 * n + 3) := by omega
                    have s5 : 0 ≤ j - (6 * n + 3) := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : u - (6 * n + 2) ≤ 0 := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : u - (6 * n + 3) ≤ 0 := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 2) ≤ 0 := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : u - (6 * n + 3) ≤ 0 := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : j - (3 * n + 3) ≤ 0 := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : u - (6 * n + 3) ≤ 0 := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : j - (6 * n + 3) ≤ 0 := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : u - (6 * n + 3) ≤ 0 := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : 0 ≤ j - (6 * n + 3) := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : u - (6 * n + 3) ≤ 0 := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 2) ≤ 0 := by omega
                have s4 : j - (3 * n + 3) ≤ 0 := by omega
                have s5 : j - (6 * n + 3) ≤ 0 := by omega
                have s6 : j - (6 * n + 4) ≤ 0 := by omega
                have s7 : j - (6 * n + 5) ≤ 0 := by omega
                have s8 : j - (9 * n + 6) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 0) := by omega
                have s12 : 0 ≤ u - (3 * n + 1) := by omega
                have s13 : 0 ≤ u - (6 * n + 2) := by omega
                have s14 : 0 ≤ u - (6 * n + 3) := by omega
                have s15 : u - (9 * n + 4) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 2) ≤ 0 := by omega
                  have s4 : j - (3 * n + 3) ≤ 0 := by omega
                  have s5 : j - (6 * n + 3) ≤ 0 := by omega
                  have s6 : j - (6 * n + 4) ≤ 0 := by omega
                  have s7 : j - (6 * n + 5) ≤ 0 := by omega
                  have s8 : j - (9 * n + 6) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 0) := by omega
                  have s12 : 0 ≤ u - (3 * n + 1) := by omega
                  have s13 : 0 ≤ u - (6 * n + 2) := by omega
                  have s14 : 0 ≤ u - (6 * n + 3) := by omega
                  have s15 : u - (9 * n + 4) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 2) := by omega
                    have s4 : j - (3 * n + 3) ≤ 0 := by omega
                    have s5 : j - (6 * n + 3) ≤ 0 := by omega
                    have s6 : j - (6 * n + 4) ≤ 0 := by omega
                    have s7 : j - (6 * n + 5) ≤ 0 := by omega
                    have s8 : j - (9 * n + 6) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 0) := by omega
                    have s12 : 0 ≤ u - (3 * n + 1) := by omega
                    have s13 : 0 ≤ u - (6 * n + 2) := by omega
                    have s14 : 0 ≤ u - (6 * n + 3) := by omega
                    have s15 : u - (9 * n + 4) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : j - (6 * n + 3) ≤ 0 := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : 0 ≤ u - (6 * n + 3) := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 2) := by omega
                      have s4 : 0 ≤ j - (3 * n + 3) := by omega
                      have s5 : 0 ≤ j - (6 * n + 3) := by omega
                      have s6 : j - (6 * n + 4) ≤ 0 := by omega
                      have s7 : j - (6 * n + 5) ≤ 0 := by omega
                      have s8 : j - (9 * n + 6) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 0) := by omega
                      have s12 : 0 ≤ u - (3 * n + 1) := by omega
                      have s13 : 0 ≤ u - (6 * n + 2) := by omega
                      have s14 : 0 ≤ u - (6 * n + 3) := by omega
                      have s15 : u - (9 * n + 4) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_3_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 3))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 3))
    (_hc : u = (6 * n + 3) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) - 1 ∨ u = (3 * n + 2) - 1 ∧ j < (6 * n + 3) + 1 - (3 * n + 2))
    (htop : v < (1 * n + 0) ∨ v = (1 * n + 0) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (5 * n + 3))) :
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (3 * n + 2)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 2) ≤ 0 := by omega
        have s3 : j - (6 * n + 4) ≤ 0 := by omega
        have s4 : j - (6 * n + 5) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 1) ≤ 0 := by omega
        have s8 : u - (6 * n + 2) ≤ 0 := by omega
        have s9 : u - (6 * n + 3) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : v - (3 * n + 2) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 2) ≤ 0 := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 1) ≤ 0 := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 2) := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 1) ≤ 0 := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 2) ≤ 0 := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 1) := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : u - (6 * n + 2) ≤ 0 := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 2) := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : u - (6 * n + 2) ≤ 0 := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 3)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : 0 ≤ u - (6 * n + 2) := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 2) ≤ 0 := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : u - (6 * n + 3) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 2) := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : u - (6 * n + 3) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : 0 ≤ u - (6 * n + 2) := by omega
            have s9 : 0 ≤ u - (6 * n + 3) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 2) ≤ 0 := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : 0 ≤ u - (6 * n + 3) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 2) := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : 0 ≤ u - (6 * n + 3) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 2) ≤ 0 := by omega
        have s3 : j - (6 * n + 4) ≤ 0 := by omega
        have s4 : j - (6 * n + 5) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 1) ≤ 0 := by omega
        have s8 : u - (6 * n + 2) ≤ 0 := by omega
        have s9 : u - (6 * n + 3) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : 0 ≤ v - (3 * n + 2) := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 2) ≤ 0 := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 1) ≤ 0 := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 2) := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 1) ≤ 0 := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 2) ≤ 0 := by omega
          have s3 : j - (6 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 1) := by omega
          have s8 : u - (6 * n + 2) ≤ 0 := by omega
          have s9 : u - (6 * n + 3) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : u - (6 * n + 2) ≤ 0 := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 2) := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : u - (6 * n + 2) ≤ 0 := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 3)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : 0 ≤ u - (6 * n + 2) := by omega
            have s9 : u - (6 * n + 3) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 2) ≤ 0 := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : u - (6 * n + 3) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 2) := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : u - (6 * n + 3) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 2) ≤ 0 := by omega
            have s3 : j - (6 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 1) := by omega
            have s8 : 0 ≤ u - (6 * n + 2) := by omega
            have s9 : 0 ≤ u - (6 * n + 3) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 2) ≤ 0 := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : 0 ≤ u - (6 * n + 3) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 2) := by omega
              have s3 : j - (6 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 1) := by omega
              have s8 : 0 ≤ u - (6 * n + 2) := by omega
              have s9 : 0 ≤ u - (6 * n + 3) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_4_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 4))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 4))
    (_hc : u = (6 * n + 4) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) ∨ u = (3 * n + 2) ∧ j < (3 * n + 2) + 1) :
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 2)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (9 * n + 8)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 1)) (u - (9 * n + 6)) (j - (3 * n + 4)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 5)) (u - (0 * n + 1)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 5)) (u - (0 * n + 0)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 4)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 4)) (u - (6 * n + 4)) (j - (6 * n + 6)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (0 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 3) ≤ 0 := by omega
        have s3 : j - (3 * n + 4) ≤ 0 := by omega
        have s4 : j - (6 * n + 5) ≤ 0 := by omega
        have s5 : j - (6 * n + 6) ≤ 0 := by omega
        have s6 : j - (9 * n + 8) ≤ 0 := by omega
        have s7 : 0 ≤ u - (0 * n + 0) := by omega
        have s8 : u - (0 * n + 1) ≤ 0 := by omega
        have s9 : 0 ≤ u - (0 * n - 1) := by omega
        have s10 : u - (3 * n + 1) ≤ 0 := by omega
        have s11 : u - (3 * n + 2) ≤ 0 := by omega
        have s12 : u - (6 * n + 3) ≤ 0 := by omega
        have s13 : u - (6 * n + 4) ≤ 0 := by omega
        have s14 : u - (6 * n + 5) ≤ 0 := by omega
        have s15 : u - (9 * n + 6) ≤ 0 := by omega
        have s16 : 0 ≤ v - (0 * n + 0) := by omega
        have s17 : 0 ≤ v - (0 * n - 1) := by omega
        have s18 : v - (3 * n + 1) ≤ 0 := by omega
        have s19 : v - (3 * n + 2) ≤ 0 := by omega
        have s20 : v - (6 * n + 4) ≤ 0 := by omega
        have s21 : v - (6 * n + 5) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (3 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : j - (6 * n + 6) ≤ 0 := by omega
          have s6 : j - (9 * n + 8) ≤ 0 := by omega
          have s7 : 0 ≤ u - (0 * n + 0) := by omega
          have s8 : u - (0 * n + 1) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n - 1) := by omega
          have s10 : u - (3 * n + 1) ≤ 0 := by omega
          have s11 : u - (3 * n + 2) ≤ 0 := by omega
          have s12 : u - (6 * n + 3) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 6) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 1) ≤ 0 := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_2 : j < (3 * n + 4)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : u - (0 * n + 1) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : 0 ≤ j - (3 * n + 4) := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : u - (0 * n + 1) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
    · by_cases H_1_1 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (3 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : j - (6 * n + 6) ≤ 0 := by omega
          have s6 : j - (9 * n + 8) ≤ 0 := by omega
          have s7 : 0 ≤ u - (0 * n + 0) := by omega
          have s8 : 0 ≤ u - (0 * n + 1) := by omega
          have s9 : 0 ≤ u - (0 * n - 1) := by omega
          have s10 : u - (3 * n + 1) ≤ 0 := by omega
          have s11 : u - (3 * n + 2) ≤ 0 := by omega
          have s12 : u - (6 * n + 3) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 6) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 1) ≤ 0 := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : 0 ≤ u - (0 * n + 1) := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : 0 ≤ j - (3 * n + 4) := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
      · by_cases H_1_2 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : 0 ≤ u - (0 * n + 1) := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : 0 ≤ u - (3 * n + 1) := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 1) ≤ 0 := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : 0 ≤ u - (3 * n + 1) := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : 0 ≤ j - (3 * n + 4) := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
        · by_cases H_1_3 : u < (6 * n + 3)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : 0 ≤ u - (3 * n + 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 2) := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 1) ≤ 0 := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 2) := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : 0 ≤ j - (3 * n + 4) := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
          · by_cases H_1_4 : u < (6 * n + 4)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 2) := by omega
                have s12 : 0 ≤ u - (6 * n + 3) := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : 0 ≤ j - (3 * n + 4) := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 2) := by omega
                have s12 : 0 ≤ u - (6 * n + 3) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 1) ≤ 0 := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 1) ≤ 0 := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : 0 ≤ j - (3 * n + 4) := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 1) ≤ 0 := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
  · by_cases H_0_1 : v < (3 * n + 2)
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (3 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : j - (6 * n + 6) ≤ 0 := by omega
          have s6 : j - (9 * n + 8) ≤ 0 := by omega
          have s7 : 0 ≤ u - (0 * n + 0) := by omega
          have s8 : u - (0 * n + 1) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n - 1) := by omega
          have s10 : u - (3 * n + 1) ≤ 0 := by omega
          have s11 : u - (3 * n + 2) ≤ 0 := by omega
          have s12 : u - (6 * n + 3) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 6) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 1) := by omega
          have s19 : v - (3 * n + 2) ≤ 0 := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : u - (0 * n + 1) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : u - (0 * n + 1) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : 0 ≤ j - (3 * n + 4) := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : u - (0 * n + 1) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : 0 ≤ u - (0 * n + 1) := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : v - (3 * n + 2) ≤ 0 := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : u - (3 * n + 1) ≤ 0 := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : 0 ≤ j - (3 * n + 4) := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : u - (3 * n + 1) ≤ 0 := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
        · by_cases H_1_2 : u < (3 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : 0 ≤ u - (3 * n + 1) := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : v - (3 * n + 2) ≤ 0 := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : u - (3 * n + 2) ≤ 0 := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : 0 ≤ j - (3 * n + 4) := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : u - (3 * n + 2) ≤ 0 := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 2) := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : v - (3 * n + 2) ≤ 0 := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : u - (6 * n + 3) ≤ 0 := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : 0 ≤ j - (3 * n + 4) := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : u - (6 * n + 3) ≤ 0 := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
            · by_cases H_1_4 : u < (6 * n + 4)
              · by_cases H_2_0 : j < (0 * n + 1)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : j - (0 * n + 1) ≤ 0 := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : j - (3 * n + 3) ≤ 0 := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : j - (3 * n + 4) ≤ 0 := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : u - (6 * n + 4) ≤ 0 := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : 0 ≤ j - (3 * n + 4) := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : u - (6 * n + 4) ≤ 0 := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : j - (0 * n + 1) ≤ 0 := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : v - (3 * n + 2) ≤ 0 := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : j - (3 * n + 3) ≤ 0 := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : v - (3 * n + 2) ≤ 0 := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : j - (3 * n + 4) ≤ 0 := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : 0 ≤ j - (3 * n + 4) := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : v - (3 * n + 2) ≤ 0 := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (3 * n + 4) ≤ 0 := by omega
          have s4 : j - (6 * n + 5) ≤ 0 := by omega
          have s5 : j - (6 * n + 6) ≤ 0 := by omega
          have s6 : j - (9 * n + 8) ≤ 0 := by omega
          have s7 : 0 ≤ u - (0 * n + 0) := by omega
          have s8 : u - (0 * n + 1) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n - 1) := by omega
          have s10 : u - (3 * n + 1) ≤ 0 := by omega
          have s11 : u - (3 * n + 2) ≤ 0 := by omega
          have s12 : u - (6 * n + 3) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 6) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 1) := by omega
          have s19 : 0 ≤ v - (3 * n + 2) := by omega
          have s20 : v - (6 * n + 4) ≤ 0 := by omega
          have s21 : v - (6 * n + 5) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : u - (0 * n + 1) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : 0 ≤ v - (3 * n + 2) := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : u - (0 * n + 1) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : 0 ≤ j - (3 * n + 4) := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : u - (0 * n + 1) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (3 * n + 4) ≤ 0 := by omega
            have s4 : j - (6 * n + 5) ≤ 0 := by omega
            have s5 : j - (6 * n + 6) ≤ 0 := by omega
            have s6 : j - (9 * n + 8) ≤ 0 := by omega
            have s7 : 0 ≤ u - (0 * n + 0) := by omega
            have s8 : 0 ≤ u - (0 * n + 1) := by omega
            have s9 : 0 ≤ u - (0 * n - 1) := by omega
            have s10 : u - (3 * n + 1) ≤ 0 := by omega
            have s11 : u - (3 * n + 2) ≤ 0 := by omega
            have s12 : u - (6 * n + 3) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 6) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 1) := by omega
            have s19 : 0 ≤ v - (3 * n + 2) := by omega
            have s20 : v - (6 * n + 4) ≤ 0 := by omega
            have s21 : v - (6 * n + 5) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : u - (3 * n + 1) ≤ 0 := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : u - (3 * n + 1) ≤ 0 := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (3 * n + 3) := by omega
                have s3 : 0 ≤ j - (3 * n + 4) := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : u - (3 * n + 1) ≤ 0 := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_right s10, max_eq_left (neg_nonneg.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
        · by_cases H_1_2 : u < (3 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (3 * n + 4) ≤ 0 := by omega
              have s4 : j - (6 * n + 5) ≤ 0 := by omega
              have s5 : j - (6 * n + 6) ≤ 0 := by omega
              have s6 : j - (9 * n + 8) ≤ 0 := by omega
              have s7 : 0 ≤ u - (0 * n + 0) := by omega
              have s8 : 0 ≤ u - (0 * n + 1) := by omega
              have s9 : 0 ≤ u - (0 * n - 1) := by omega
              have s10 : 0 ≤ u - (3 * n + 1) := by omega
              have s11 : u - (3 * n + 2) ≤ 0 := by omega
              have s12 : u - (6 * n + 3) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 6) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 1) := by omega
              have s19 : 0 ≤ v - (3 * n + 2) := by omega
              have s20 : v - (6 * n + 4) ≤ 0 := by omega
              have s21 : v - (6 * n + 5) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : u - (3 * n + 2) ≤ 0 := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : u - (3 * n + 2) ≤ 0 := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (3 * n + 3) := by omega
                  have s3 : 0 ≤ j - (3 * n + 4) := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : u - (3 * n + 2) ≤ 0 := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : j - (3 * n + 3) ≤ 0 := by omega
                have s3 : j - (3 * n + 4) ≤ 0 := by omega
                have s4 : j - (6 * n + 5) ≤ 0 := by omega
                have s5 : j - (6 * n + 6) ≤ 0 := by omega
                have s6 : j - (9 * n + 8) ≤ 0 := by omega
                have s7 : 0 ≤ u - (0 * n + 0) := by omega
                have s8 : 0 ≤ u - (0 * n + 1) := by omega
                have s9 : 0 ≤ u - (0 * n - 1) := by omega
                have s10 : 0 ≤ u - (3 * n + 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 2) := by omega
                have s12 : u - (6 * n + 3) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 6) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 1) := by omega
                have s19 : 0 ≤ v - (3 * n + 2) := by omega
                have s20 : v - (6 * n + 4) ≤ 0 := by omega
                have s21 : v - (6 * n + 5) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : u - (6 * n + 3) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : u - (6 * n + 3) ≤ 0 := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (3 * n + 3) := by omega
                    have s3 : 0 ≤ j - (3 * n + 4) := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : u - (6 * n + 3) ≤ 0 := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
            · by_cases H_1_4 : u < (6 * n + 4)
              · by_cases H_2_0 : j < (0 * n + 1)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : j - (0 * n + 1) ≤ 0 := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : j - (3 * n + 3) ≤ 0 := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : j - (3 * n + 4) ≤ 0 := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : u - (6 * n + 4) ≤ 0 := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : 0 ≤ j - (3 * n + 4) := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : u - (6 * n + 4) ≤ 0 := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : j - (0 * n + 1) ≤ 0 := by omega
                  have s2 : j - (3 * n + 3) ≤ 0 := by omega
                  have s3 : j - (3 * n + 4) ≤ 0 := by omega
                  have s4 : j - (6 * n + 5) ≤ 0 := by omega
                  have s5 : j - (6 * n + 6) ≤ 0 := by omega
                  have s6 : j - (9 * n + 8) ≤ 0 := by omega
                  have s7 : 0 ≤ u - (0 * n + 0) := by omega
                  have s8 : 0 ≤ u - (0 * n + 1) := by omega
                  have s9 : 0 ≤ u - (0 * n - 1) := by omega
                  have s10 : 0 ≤ u - (3 * n + 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 2) := by omega
                  have s12 : 0 ≤ u - (6 * n + 3) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 6) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 1) := by omega
                  have s19 : 0 ≤ v - (3 * n + 2) := by omega
                  have s20 : v - (6 * n + 4) ≤ 0 := by omega
                  have s21 : v - (6 * n + 5) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : j - (3 * n + 3) ≤ 0 := by omega
                    have s3 : j - (3 * n + 4) ≤ 0 := by omega
                    have s4 : j - (6 * n + 5) ≤ 0 := by omega
                    have s5 : j - (6 * n + 6) ≤ 0 := by omega
                    have s6 : j - (9 * n + 8) ≤ 0 := by omega
                    have s7 : 0 ≤ u - (0 * n + 0) := by omega
                    have s8 : 0 ≤ u - (0 * n + 1) := by omega
                    have s9 : 0 ≤ u - (0 * n - 1) := by omega
                    have s10 : 0 ≤ u - (3 * n + 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 2) := by omega
                    have s12 : 0 ≤ u - (6 * n + 3) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 6) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 1) := by omega
                    have s19 : 0 ≤ v - (3 * n + 2) := by omega
                    have s20 : v - (6 * n + 4) ≤ 0 := by omega
                    have s21 : v - (6 * n + 5) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : j - (3 * n + 4) ≤ 0 := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (3 * n + 3) := by omega
                      have s3 : 0 ≤ j - (3 * n + 4) := by omega
                      have s4 : j - (6 * n + 5) ≤ 0 := by omega
                      have s5 : j - (6 * n + 6) ≤ 0 := by omega
                      have s6 : j - (9 * n + 8) ≤ 0 := by omega
                      have s7 : 0 ≤ u - (0 * n + 0) := by omega
                      have s8 : 0 ≤ u - (0 * n + 1) := by omega
                      have s9 : 0 ≤ u - (0 * n - 1) := by omega
                      have s10 : 0 ≤ u - (3 * n + 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 2) := by omega
                      have s12 : 0 ≤ u - (6 * n + 3) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 6) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 1) := by omega
                      have s19 : 0 ≤ v - (3 * n + 2) := by omega
                      have s20 : v - (6 * n + 4) ≤ 0 := by omega
                      have s21 : v - (6 * n + 5) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_4_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 4))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 4))
    (_hc : u = (6 * n + 4) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) ∨ u = (3 * n + 2) ∧ j < (3 * n + 2) + 1)
    (htop : v < (1 * n + 0) ∨ v = (1 * n + 0) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (1 * n + 2))) :
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 1) (v - (3 * n + 2)) (u - (3 * n + 2)) (j - (3 * n + 3)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 3) ≤ 0 := by omega
        have s3 : j - (6 * n + 5) ≤ 0 := by omega
        have s4 : j - (6 * n + 6) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 2) ≤ 0 := by omega
        have s8 : u - (6 * n + 3) ≤ 0 := by omega
        have s9 : u - (6 * n + 4) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : v - (3 * n + 2) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 3) := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 3)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 2) := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 2) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 3) ≤ 0 := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 3) ≤ 0 := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 3) := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : u - (6 * n + 4) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : u - (6 * n + 4) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 3) := by omega
            have s9 : 0 ≤ u - (6 * n + 4) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 2) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : 0 ≤ u - (6 * n + 4) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : 0 ≤ u - (6 * n + 4) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 2) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 3) ≤ 0 := by omega
        have s3 : j - (6 * n + 5) ≤ 0 := by omega
        have s4 : j - (6 * n + 6) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 2) ≤ 0 := by omega
        have s8 : u - (6 * n + 3) ≤ 0 := by omega
        have s9 : u - (6 * n + 4) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : 0 ≤ v - (3 * n + 2) := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 3) := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 3)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 5) ≤ 0 := by omega
          have s4 : j - (6 * n + 6) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 2) := by omega
          have s8 : u - (6 * n + 3) ≤ 0 := by omega
          have s9 : u - (6 * n + 4) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 2) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 3) ≤ 0 := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 3) ≤ 0 := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 3) := by omega
            have s9 : u - (6 * n + 4) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : u - (6 * n + 4) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : u - (6 * n + 4) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 5) ≤ 0 := by omega
            have s4 : j - (6 * n + 6) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 3) := by omega
            have s9 : 0 ≤ u - (6 * n + 4) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 2) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : 0 ≤ u - (6 * n + 4) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 5) ≤ 0 := by omega
              have s4 : j - (6 * n + 6) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 3) := by omega
              have s9 : 0 ≤ u - (6 * n + 4) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 2) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_5_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 3))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 5))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 5))
    (_hc : u = (6 * n + 5) → j = 0)
    (_hd : v = (3 * n + 3) → u < (3 * n + 3) - 1 ∨ u = (3 * n + 3) - 1 ∧ j < (6 * n + 5) + 1 - (3 * n + 3)) :
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (6 * n + 7)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 3)) (u - (3 * n + 2)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 3)) (u - (3 * n + 1)) (j - (9 * n + 9)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (9 * n + 7)) (j - (3 * n + 4)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 7)) (u - (0 * n + 0)) (j - (0 * n - 1)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 7)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 6)) (u - (6 * n + 5)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 6)) (u - (6 * n + 4)) (j - (6 * n + 6)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : 0 ≤ j - (0 * n - 1) := by omega
        have s3 : j - (3 * n + 3) ≤ 0 := by omega
        have s4 : j - (3 * n + 4) ≤ 0 := by omega
        have s5 : j - (6 * n + 5) ≤ 0 := by omega
        have s6 : j - (6 * n + 6) ≤ 0 := by omega
        have s7 : j - (6 * n + 7) ≤ 0 := by omega
        have s8 : j - (9 * n + 9) ≤ 0 := by omega
        have s9 : 0 ≤ u - (0 * n + 0) := by omega
        have s10 : 0 ≤ u - (0 * n - 1) := by omega
        have s11 : u - (3 * n + 1) ≤ 0 := by omega
        have s12 : u - (3 * n + 2) ≤ 0 := by omega
        have s13 : u - (6 * n + 4) ≤ 0 := by omega
        have s14 : u - (6 * n + 5) ≤ 0 := by omega
        have s15 : u - (9 * n + 7) ≤ 0 := by omega
        have s16 : 0 ≤ v - (0 * n + 0) := by omega
        have s17 : 0 ≤ v - (0 * n - 1) := by omega
        have s18 : v - (3 * n + 2) ≤ 0 := by omega
        have s19 : v - (3 * n + 3) ≤ 0 := by omega
        have s20 : v - (6 * n + 6) ≤ 0 := by omega
        have s21 : v - (6 * n + 7) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 3) ≤ 0 := by omega
          have s4 : j - (3 * n + 4) ≤ 0 := by omega
          have s5 : j - (6 * n + 5) ≤ 0 := by omega
          have s6 : j - (6 * n + 6) ≤ 0 := by omega
          have s7 : j - (6 * n + 7) ≤ 0 := by omega
          have s8 : j - (9 * n + 9) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 1) ≤ 0 := by omega
          have s12 : u - (3 * n + 2) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 7) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 2) ≤ 0 := by omega
          have s19 : v - (3 * n + 3) ≤ 0 := by omega
          have s20 : v - (6 * n + 6) ≤ 0 := by omega
          have s21 : v - (6 * n + 7) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_2 : j < (3 * n + 4)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : 0 ≤ j - (3 * n + 3) := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 1) ≤ 0 := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 2) ≤ 0 := by omega
            have s19 : v - (3 * n + 3) ≤ 0 := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_3 : j < (6 * n + 5)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 3) := by omega
              have s4 : 0 ≤ j - (3 * n + 4) := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 1) ≤ 0 := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 3) := by omega
              have s4 : 0 ≤ j - (3 * n + 4) := by omega
              have s5 : 0 ≤ j - (6 * n + 5) := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 1) ≤ 0 := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
    · by_cases H_1_1 : u < (3 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 3) ≤ 0 := by omega
          have s4 : j - (3 * n + 4) ≤ 0 := by omega
          have s5 : j - (6 * n + 5) ≤ 0 := by omega
          have s6 : j - (6 * n + 6) ≤ 0 := by omega
          have s7 : j - (6 * n + 7) ≤ 0 := by omega
          have s8 : j - (9 * n + 9) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : 0 ≤ u - (3 * n + 1) := by omega
          have s12 : u - (3 * n + 2) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 7) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : v - (3 * n + 2) ≤ 0 := by omega
          have s19 : v - (3 * n + 3) ≤ 0 := by omega
          have s20 : v - (6 * n + 6) ≤ 0 := by omega
          have s21 : v - (6 * n + 7) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 1) := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 2) ≤ 0 := by omega
            have s19 : v - (3 * n + 3) ≤ 0 := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 3) := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 2) ≤ 0 := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : 0 ≤ j - (6 * n + 5) := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 2) ≤ 0 := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 1) := by omega
            have s12 : 0 ≤ u - (3 * n + 2) := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : v - (3 * n + 2) ≤ 0 := by omega
            have s19 : v - (3 * n + 3) ≤ 0 := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : 0 ≤ u - (3 * n + 2) := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 2) ≤ 0 := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 2) ≤ 0 := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : 0 ≤ j - (6 * n + 5) := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 2) ≤ 0 := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_3 : u < (6 * n + 5)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : 0 ≤ u - (3 * n + 2) := by omega
              have s13 : 0 ≤ u - (6 * n + 4) := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 2) ≤ 0 := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 2) ≤ 0 := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 2) ≤ 0 := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : 0 ≤ j - (6 * n + 5) := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 2) ≤ 0 := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : 0 ≤ u - (3 * n + 2) := by omega
              have s13 : 0 ≤ u - (6 * n + 4) := by omega
              have s14 : 0 ≤ u - (6 * n + 5) := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : v - (3 * n + 2) ≤ 0 := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : 0 ≤ u - (6 * n + 5) := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : v - (3 * n + 2) ≤ 0 := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : 0 ≤ u - (6 * n + 5) := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : v - (3 * n + 2) ≤ 0 := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : 0 ≤ u - (6 * n + 5) := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 2) ≤ 0 := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : 0 ≤ j - (6 * n + 5) := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : 0 ≤ u - (6 * n + 5) := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : v - (3 * n + 2) ≤ 0 := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_right s18, max_eq_left (neg_nonneg.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
  · by_cases H_0_1 : v < (3 * n + 3)
    · by_cases H_1_0 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 3) ≤ 0 := by omega
          have s4 : j - (3 * n + 4) ≤ 0 := by omega
          have s5 : j - (6 * n + 5) ≤ 0 := by omega
          have s6 : j - (6 * n + 6) ≤ 0 := by omega
          have s7 : j - (6 * n + 7) ≤ 0 := by omega
          have s8 : j - (9 * n + 9) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 1) ≤ 0 := by omega
          have s12 : u - (3 * n + 2) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 7) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 2) := by omega
          have s19 : v - (3 * n + 3) ≤ 0 := by omega
          have s20 : v - (6 * n + 6) ≤ 0 := by omega
          have s21 : v - (6 * n + 7) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 1) ≤ 0 := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 2) := by omega
            have s19 : v - (3 * n + 3) ≤ 0 := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 3) := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 1) ≤ 0 := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 1) ≤ 0 := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : 0 ≤ j - (6 * n + 5) := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 1) ≤ 0 := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_1 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 1) := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 2) := by omega
            have s19 : v - (3 * n + 3) ≤ 0 := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : u - (3 * n + 2) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : 0 ≤ j - (6 * n + 5) := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : u - (3 * n + 2) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_2 : u < (6 * n + 4)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : 0 ≤ u - (3 * n + 2) := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : v - (3 * n + 3) ≤ 0 := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : 0 ≤ j - (6 * n + 5) := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_1_3 : u < (6 * n + 5)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 3) ≤ 0 := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : j - (3 * n + 4) ≤ 0 := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : j - (6 * n + 5) ≤ 0 := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : v - (3 * n + 3) ≤ 0 := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : 0 ≤ j - (6 * n + 5) := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : v - (3 * n + 3) ≤ 0 := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : 0 ≤ u - (6 * n + 5) := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : v - (3 * n + 3) ≤ 0 := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 3) ≤ 0 := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : 0 ≤ u - (6 * n + 5) := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : v - (3 * n + 3) ≤ 0 := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : j - (3 * n + 4) ≤ 0 := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : 0 ≤ u - (6 * n + 5) := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : v - (3 * n + 3) ≤ 0 := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : j - (6 * n + 5) ≤ 0 := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : 0 ≤ u - (6 * n + 5) := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : v - (3 * n + 3) ≤ 0 := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : 0 ≤ j - (6 * n + 5) := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : 0 ≤ u - (6 * n + 5) := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : v - (3 * n + 3) ≤ 0 := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_right s19, max_eq_left (neg_nonneg.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
    · by_cases H_1_0 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : 0 ≤ j - (0 * n - 1) := by omega
          have s3 : j - (3 * n + 3) ≤ 0 := by omega
          have s4 : j - (3 * n + 4) ≤ 0 := by omega
          have s5 : j - (6 * n + 5) ≤ 0 := by omega
          have s6 : j - (6 * n + 6) ≤ 0 := by omega
          have s7 : j - (6 * n + 7) ≤ 0 := by omega
          have s8 : j - (9 * n + 9) ≤ 0 := by omega
          have s9 : 0 ≤ u - (0 * n + 0) := by omega
          have s10 : 0 ≤ u - (0 * n - 1) := by omega
          have s11 : u - (3 * n + 1) ≤ 0 := by omega
          have s12 : u - (3 * n + 2) ≤ 0 := by omega
          have s13 : u - (6 * n + 4) ≤ 0 := by omega
          have s14 : u - (6 * n + 5) ≤ 0 := by omega
          have s15 : u - (9 * n + 7) ≤ 0 := by omega
          have s16 : 0 ≤ v - (0 * n + 0) := by omega
          have s17 : 0 ≤ v - (0 * n - 1) := by omega
          have s18 : 0 ≤ v - (3 * n + 2) := by omega
          have s19 : 0 ≤ v - (3 * n + 3) := by omega
          have s20 : v - (6 * n + 6) ≤ 0 := by omega
          have s21 : v - (6 * n + 7) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : u - (3 * n + 1) ≤ 0 := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 2) := by omega
            have s19 : 0 ≤ v - (3 * n + 3) := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : 0 ≤ j - (3 * n + 3) := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : u - (3 * n + 1) ≤ 0 := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : 0 ≤ v - (3 * n + 3) := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 1) ≤ 0 := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : 0 ≤ j - (3 * n + 4) := by omega
                have s5 : 0 ≤ j - (6 * n + 5) := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : u - (3 * n + 1) ≤ 0 := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_right s11, max_eq_left (neg_nonneg.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
      · by_cases H_1_1 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : 0 ≤ j - (0 * n - 1) := by omega
            have s3 : j - (3 * n + 3) ≤ 0 := by omega
            have s4 : j - (3 * n + 4) ≤ 0 := by omega
            have s5 : j - (6 * n + 5) ≤ 0 := by omega
            have s6 : j - (6 * n + 6) ≤ 0 := by omega
            have s7 : j - (6 * n + 7) ≤ 0 := by omega
            have s8 : j - (9 * n + 9) ≤ 0 := by omega
            have s9 : 0 ≤ u - (0 * n + 0) := by omega
            have s10 : 0 ≤ u - (0 * n - 1) := by omega
            have s11 : 0 ≤ u - (3 * n + 1) := by omega
            have s12 : u - (3 * n + 2) ≤ 0 := by omega
            have s13 : u - (6 * n + 4) ≤ 0 := by omega
            have s14 : u - (6 * n + 5) ≤ 0 := by omega
            have s15 : u - (9 * n + 7) ≤ 0 := by omega
            have s16 : 0 ≤ v - (0 * n + 0) := by omega
            have s17 : 0 ≤ v - (0 * n - 1) := by omega
            have s18 : 0 ≤ v - (3 * n + 2) := by omega
            have s19 : 0 ≤ v - (3 * n + 3) := by omega
            have s20 : v - (6 * n + 6) ≤ 0 := by omega
            have s21 : v - (6 * n + 7) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : u - (3 * n + 2) ≤ 0 := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : 0 ≤ v - (3 * n + 3) := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : 0 ≤ j - (3 * n + 3) := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : u - (3 * n + 2) ≤ 0 := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : u - (3 * n + 2) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : 0 ≤ v - (3 * n + 3) := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : 0 ≤ j - (3 * n + 4) := by omega
                  have s5 : 0 ≤ j - (6 * n + 5) := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : u - (3 * n + 2) ≤ 0 := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : 0 ≤ v - (3 * n + 3) := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
        · by_cases H_1_2 : u < (6 * n + 4)
          · by_cases H_2_0 : j < (0 * n + 1)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : j - (0 * n + 1) ≤ 0 := by omega
              have s2 : 0 ≤ j - (0 * n - 1) := by omega
              have s3 : j - (3 * n + 3) ≤ 0 := by omega
              have s4 : j - (3 * n + 4) ≤ 0 := by omega
              have s5 : j - (6 * n + 5) ≤ 0 := by omega
              have s6 : j - (6 * n + 6) ≤ 0 := by omega
              have s7 : j - (6 * n + 7) ≤ 0 := by omega
              have s8 : j - (9 * n + 9) ≤ 0 := by omega
              have s9 : 0 ≤ u - (0 * n + 0) := by omega
              have s10 : 0 ≤ u - (0 * n - 1) := by omega
              have s11 : 0 ≤ u - (3 * n + 1) := by omega
              have s12 : 0 ≤ u - (3 * n + 2) := by omega
              have s13 : u - (6 * n + 4) ≤ 0 := by omega
              have s14 : u - (6 * n + 5) ≤ 0 := by omega
              have s15 : u - (9 * n + 7) ≤ 0 := by omega
              have s16 : 0 ≤ v - (0 * n + 0) := by omega
              have s17 : 0 ≤ v - (0 * n - 1) := by omega
              have s18 : 0 ≤ v - (3 * n + 2) := by omega
              have s19 : 0 ≤ v - (3 * n + 3) := by omega
              have s20 : v - (6 * n + 6) ≤ 0 := by omega
              have s21 : v - (6 * n + 7) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : 0 ≤ j - (0 * n + 1) := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : u - (6 * n + 4) ≤ 0 := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : 0 ≤ j - (3 * n + 3) := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : u - (6 * n + 4) ≤ 0 := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : 0 ≤ v - (3 * n + 3) := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : 0 ≤ v - (3 * n + 3) := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : 0 ≤ j - (3 * n + 4) := by omega
                    have s5 : 0 ≤ j - (6 * n + 5) := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : u - (6 * n + 4) ≤ 0 := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : 0 ≤ v - (3 * n + 3) := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_right s13, max_eq_left (neg_nonneg.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
          · by_cases H_1_3 : u < (6 * n + 5)
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : u - (6 * n + 5) ≤ 0 := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 3) ≤ 0 := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : u - (6 * n + 5) ≤ 0 := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : 0 ≤ v - (3 * n + 3) := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : j - (3 * n + 4) ≤ 0 := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : u - (6 * n + 5) ≤ 0 := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : 0 ≤ v - (3 * n + 3) := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : j - (6 * n + 5) ≤ 0 := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : 0 ≤ v - (3 * n + 3) := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : 0 ≤ j - (6 * n + 5) := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : u - (6 * n + 5) ≤ 0 := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : 0 ≤ v - (3 * n + 3) := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_right s14, max_eq_left (neg_nonneg.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                have s1 : j - (0 * n + 1) ≤ 0 := by omega
                have s2 : 0 ≤ j - (0 * n - 1) := by omega
                have s3 : j - (3 * n + 3) ≤ 0 := by omega
                have s4 : j - (3 * n + 4) ≤ 0 := by omega
                have s5 : j - (6 * n + 5) ≤ 0 := by omega
                have s6 : j - (6 * n + 6) ≤ 0 := by omega
                have s7 : j - (6 * n + 7) ≤ 0 := by omega
                have s8 : j - (9 * n + 9) ≤ 0 := by omega
                have s9 : 0 ≤ u - (0 * n + 0) := by omega
                have s10 : 0 ≤ u - (0 * n - 1) := by omega
                have s11 : 0 ≤ u - (3 * n + 1) := by omega
                have s12 : 0 ≤ u - (3 * n + 2) := by omega
                have s13 : 0 ≤ u - (6 * n + 4) := by omega
                have s14 : 0 ≤ u - (6 * n + 5) := by omega
                have s15 : u - (9 * n + 7) ≤ 0 := by omega
                have s16 : 0 ≤ v - (0 * n + 0) := by omega
                have s17 : 0 ≤ v - (0 * n - 1) := by omega
                have s18 : 0 ≤ v - (3 * n + 2) := by omega
                have s19 : 0 ≤ v - (3 * n + 3) := by omega
                have s20 : v - (6 * n + 6) ≤ 0 := by omega
                have s21 : v - (6 * n + 7) ≤ 0 := by omega
                simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                  have s1 : 0 ≤ j - (0 * n + 1) := by omega
                  have s2 : 0 ≤ j - (0 * n - 1) := by omega
                  have s3 : j - (3 * n + 3) ≤ 0 := by omega
                  have s4 : j - (3 * n + 4) ≤ 0 := by omega
                  have s5 : j - (6 * n + 5) ≤ 0 := by omega
                  have s6 : j - (6 * n + 6) ≤ 0 := by omega
                  have s7 : j - (6 * n + 7) ≤ 0 := by omega
                  have s8 : j - (9 * n + 9) ≤ 0 := by omega
                  have s9 : 0 ≤ u - (0 * n + 0) := by omega
                  have s10 : 0 ≤ u - (0 * n - 1) := by omega
                  have s11 : 0 ≤ u - (3 * n + 1) := by omega
                  have s12 : 0 ≤ u - (3 * n + 2) := by omega
                  have s13 : 0 ≤ u - (6 * n + 4) := by omega
                  have s14 : 0 ≤ u - (6 * n + 5) := by omega
                  have s15 : u - (9 * n + 7) ≤ 0 := by omega
                  have s16 : 0 ≤ v - (0 * n + 0) := by omega
                  have s17 : 0 ≤ v - (0 * n - 1) := by omega
                  have s18 : 0 ≤ v - (3 * n + 2) := by omega
                  have s19 : 0 ≤ v - (3 * n + 3) := by omega
                  have s20 : v - (6 * n + 6) ≤ 0 := by omega
                  have s21 : v - (6 * n + 7) ≤ 0 := by omega
                  simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                    have s1 : 0 ≤ j - (0 * n + 1) := by omega
                    have s2 : 0 ≤ j - (0 * n - 1) := by omega
                    have s3 : 0 ≤ j - (3 * n + 3) := by omega
                    have s4 : j - (3 * n + 4) ≤ 0 := by omega
                    have s5 : j - (6 * n + 5) ≤ 0 := by omega
                    have s6 : j - (6 * n + 6) ≤ 0 := by omega
                    have s7 : j - (6 * n + 7) ≤ 0 := by omega
                    have s8 : j - (9 * n + 9) ≤ 0 := by omega
                    have s9 : 0 ≤ u - (0 * n + 0) := by omega
                    have s10 : 0 ≤ u - (0 * n - 1) := by omega
                    have s11 : 0 ≤ u - (3 * n + 1) := by omega
                    have s12 : 0 ≤ u - (3 * n + 2) := by omega
                    have s13 : 0 ≤ u - (6 * n + 4) := by omega
                    have s14 : 0 ≤ u - (6 * n + 5) := by omega
                    have s15 : u - (9 * n + 7) ≤ 0 := by omega
                    have s16 : 0 ≤ v - (0 * n + 0) := by omega
                    have s17 : 0 ≤ v - (0 * n - 1) := by omega
                    have s18 : 0 ≤ v - (3 * n + 2) := by omega
                    have s19 : 0 ≤ v - (3 * n + 3) := by omega
                    have s20 : v - (6 * n + 6) ≤ 0 := by omega
                    have s21 : v - (6 * n + 7) ≤ 0 := by omega
                    simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : j - (6 * n + 5) ≤ 0 := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : 0 ≤ u - (6 * n + 5) := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : 0 ≤ v - (3 * n + 3) := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_right s5, max_eq_left (neg_nonneg.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega
                    · have s0 : 0 ≤ j - (0 * n + 0) := by omega
                      have s1 : 0 ≤ j - (0 * n + 1) := by omega
                      have s2 : 0 ≤ j - (0 * n - 1) := by omega
                      have s3 : 0 ≤ j - (3 * n + 3) := by omega
                      have s4 : 0 ≤ j - (3 * n + 4) := by omega
                      have s5 : 0 ≤ j - (6 * n + 5) := by omega
                      have s6 : j - (6 * n + 6) ≤ 0 := by omega
                      have s7 : j - (6 * n + 7) ≤ 0 := by omega
                      have s8 : j - (9 * n + 9) ≤ 0 := by omega
                      have s9 : 0 ≤ u - (0 * n + 0) := by omega
                      have s10 : 0 ≤ u - (0 * n - 1) := by omega
                      have s11 : 0 ≤ u - (3 * n + 1) := by omega
                      have s12 : 0 ≤ u - (3 * n + 2) := by omega
                      have s13 : 0 ≤ u - (6 * n + 4) := by omega
                      have s14 : 0 ≤ u - (6 * n + 5) := by omega
                      have s15 : u - (9 * n + 7) ≤ 0 := by omega
                      have s16 : 0 ≤ v - (0 * n + 0) := by omega
                      have s17 : 0 ≤ v - (0 * n - 1) := by omega
                      have s18 : 0 ≤ v - (3 * n + 2) := by omega
                      have s19 : 0 ≤ v - (3 * n + 3) := by omega
                      have s20 : v - (6 * n + 6) ≤ 0 := by omega
                      have s21 : v - (6 * n + 7) ≤ 0 := by omega
                      simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_left s3, max_eq_right (neg_nonpos.mpr s3), max_eq_left s4, max_eq_right (neg_nonpos.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_right s6, max_eq_left (neg_nonneg.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12), max_eq_left s13, max_eq_right (neg_nonpos.mpr s13), max_eq_left s14, max_eq_right (neg_nonpos.mpr s14), max_eq_right s15, max_eq_left (neg_nonneg.mpr s15), max_eq_left s16, max_eq_right (neg_nonpos.mpr s16), max_eq_left s17, max_eq_right (neg_nonpos.mpr s17), max_eq_left s18, max_eq_right (neg_nonpos.mpr s18), max_eq_left s19, max_eq_right (neg_nonpos.mpr s19), max_eq_right s20, max_eq_left (neg_nonneg.mpr s20), max_eq_right s21, max_eq_left (neg_nonneg.mpr s21)]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_5_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 3))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 5))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 5))
    (_hc : u = (6 * n + 5) → j = 0)
    (_hd : v = (3 * n + 3) → u < (3 * n + 3) - 1 ∨ u = (3 * n + 3) - 1 ∧ j < (6 * n + 5) + 1 - (3 * n + 3))
    (htop : v < (1 * n + 1) ∨ v = (1 * n + 1) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (5 * n + 5))) :
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (6 * n + 7)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 1) (v - (3 * n + 3)) (u - (3 * n + 2)) (j - (3 * n + 3)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 3)
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 3) ≤ 0 := by omega
        have s3 : j - (6 * n + 6) ≤ 0 := by omega
        have s4 : j - (6 * n + 7) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 2) ≤ 0 := by omega
        have s8 : u - (6 * n + 4) ≤ 0 := by omega
        have s9 : u - (6 * n + 5) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : v - (3 * n + 3) ≤ 0 := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 3) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 3) := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 3) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 4)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 2) := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : v - (3 * n + 3) ≤ 0 := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 4) ≤ 0 := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 3) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 4) ≤ 0 := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 3) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 5)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 4) := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 3) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : u - (6 * n + 5) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 3) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : u - (6 * n + 5) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 3) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 4) := by omega
            have s9 : 0 ≤ u - (6 * n + 5) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : v - (3 * n + 3) ≤ 0 := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : 0 ≤ u - (6 * n + 5) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 3) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : 0 ≤ u - (6 * n + 5) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : v - (3 * n + 3) ≤ 0 := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_right s12, max_eq_left (neg_nonneg.mpr s12)]
              omega
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · have s0 : 0 ≤ j - (0 * n + 0) := by omega
        have s1 : j - (0 * n + 1) ≤ 0 := by omega
        have s2 : j - (3 * n + 3) ≤ 0 := by omega
        have s3 : j - (6 * n + 6) ≤ 0 := by omega
        have s4 : j - (6 * n + 7) ≤ 0 := by omega
        have s5 : 0 ≤ u - (0 * n + 0) := by omega
        have s6 : 0 ≤ u - (0 * n - 1) := by omega
        have s7 : u - (3 * n + 2) ≤ 0 := by omega
        have s8 : u - (6 * n + 4) ≤ 0 := by omega
        have s9 : u - (6 * n + 5) ≤ 0 := by omega
        have s10 : 0 ≤ v - (0 * n + 0) := by omega
        have s11 : 0 ≤ v - (0 * n - 1) := by omega
        have s12 : 0 ≤ v - (3 * n + 3) := by omega
        simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 3) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : 0 ≤ j - (0 * n + 1) := by omega
          have s2 : 0 ≤ j - (3 * n + 3) := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : u - (3 * n + 2) ≤ 0 := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 3) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_right s7, max_eq_left (neg_nonneg.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
    · by_cases H_1_1 : u < (6 * n + 4)
      · by_cases H_2_0 : j < (0 * n + 1)
        · have s0 : 0 ≤ j - (0 * n + 0) := by omega
          have s1 : j - (0 * n + 1) ≤ 0 := by omega
          have s2 : j - (3 * n + 3) ≤ 0 := by omega
          have s3 : j - (6 * n + 6) ≤ 0 := by omega
          have s4 : j - (6 * n + 7) ≤ 0 := by omega
          have s5 : 0 ≤ u - (0 * n + 0) := by omega
          have s6 : 0 ≤ u - (0 * n - 1) := by omega
          have s7 : 0 ≤ u - (3 * n + 2) := by omega
          have s8 : u - (6 * n + 4) ≤ 0 := by omega
          have s9 : u - (6 * n + 5) ≤ 0 := by omega
          have s10 : 0 ≤ v - (0 * n + 0) := by omega
          have s11 : 0 ≤ v - (0 * n - 1) := by omega
          have s12 : 0 ≤ v - (3 * n + 3) := by omega
          simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 4) ≤ 0 := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 3) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : 0 ≤ j - (0 * n + 1) := by omega
            have s2 : 0 ≤ j - (3 * n + 3) := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : u - (6 * n + 4) ≤ 0 := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 3) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_right s8, max_eq_left (neg_nonneg.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
      · by_cases H_1_2 : u < (6 * n + 5)
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 4) := by omega
            have s9 : u - (6 * n + 5) ≤ 0 := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 3) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : u - (6 * n + 5) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 3) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : u - (6 * n + 5) ≤ 0 := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 3) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_right s9, max_eq_left (neg_nonneg.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · have s0 : 0 ≤ j - (0 * n + 0) := by omega
            have s1 : j - (0 * n + 1) ≤ 0 := by omega
            have s2 : j - (3 * n + 3) ≤ 0 := by omega
            have s3 : j - (6 * n + 6) ≤ 0 := by omega
            have s4 : j - (6 * n + 7) ≤ 0 := by omega
            have s5 : 0 ≤ u - (0 * n + 0) := by omega
            have s6 : 0 ≤ u - (0 * n - 1) := by omega
            have s7 : 0 ≤ u - (3 * n + 2) := by omega
            have s8 : 0 ≤ u - (6 * n + 4) := by omega
            have s9 : 0 ≤ u - (6 * n + 5) := by omega
            have s10 : 0 ≤ v - (0 * n + 0) := by omega
            have s11 : 0 ≤ v - (0 * n - 1) := by omega
            have s12 : 0 ≤ v - (3 * n + 3) := by omega
            simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_right s1, max_eq_left (neg_nonneg.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : j - (3 * n + 3) ≤ 0 := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : 0 ≤ u - (6 * n + 5) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 3) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_right s2, max_eq_left (neg_nonneg.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega
            · have s0 : 0 ≤ j - (0 * n + 0) := by omega
              have s1 : 0 ≤ j - (0 * n + 1) := by omega
              have s2 : 0 ≤ j - (3 * n + 3) := by omega
              have s3 : j - (6 * n + 6) ≤ 0 := by omega
              have s4 : j - (6 * n + 7) ≤ 0 := by omega
              have s5 : 0 ≤ u - (0 * n + 0) := by omega
              have s6 : 0 ≤ u - (0 * n - 1) := by omega
              have s7 : 0 ≤ u - (3 * n + 2) := by omega
              have s8 : 0 ≤ u - (6 * n + 4) := by omega
              have s9 : 0 ≤ u - (6 * n + 5) := by omega
              have s10 : 0 ≤ v - (0 * n + 0) := by omega
              have s11 : 0 ≤ v - (0 * n - 1) := by omega
              have s12 : 0 ≤ v - (3 * n + 3) := by omega
              simp only [max_eq_left s0, max_eq_right (neg_nonpos.mpr s0), max_eq_left s1, max_eq_right (neg_nonpos.mpr s1), max_eq_left s2, max_eq_right (neg_nonpos.mpr s2), max_eq_right s3, max_eq_left (neg_nonneg.mpr s3), max_eq_right s4, max_eq_left (neg_nonneg.mpr s4), max_eq_left s5, max_eq_right (neg_nonpos.mpr s5), max_eq_left s6, max_eq_right (neg_nonpos.mpr s6), max_eq_left s7, max_eq_right (neg_nonpos.mpr s7), max_eq_left s8, max_eq_right (neg_nonpos.mpr s8), max_eq_left s9, max_eq_right (neg_nonpos.mpr s9), max_eq_left s10, max_eq_right (neg_nonpos.mpr s10), max_eq_left s11, max_eq_right (neg_nonpos.mpr s11), max_eq_left s12, max_eq_right (neg_nonpos.mpr s12)]
              omega

end A369818
