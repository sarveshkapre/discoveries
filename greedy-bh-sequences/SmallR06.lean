module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  by_cases h0 : (u + j) ≥ (8)
  · by_cases h1 : (q + v) ≤ (3)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + j) ≥ (5)
      · by_cases h3 : (q + v + j) ≥ (8)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (q + j) ≤ (2)
    · by_cases h5 : (q + u) ≤ (2)
      · by_cases h6 : (v + u + j) ≤ (4)
        · by_cases h7 : (q + v + u + j) ≤ (4)
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h8 : (q + v) ≤ (3)
        · by_cases h9 : (u + j) ≥ (2)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (q + u) ≤ (3)
          · refine ⟨0,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h11 : (q + v + u) ≥ (7)
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h12 : (q + u) ≤ (1)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h13 : (q + v + j) ≤ (4)
        · by_cases h14 : (u + j) ≥ (2)
          · by_cases h15 : (q + v) ≤ (3)
            · by_cases h16 : (u) ≥ (1)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h17 : (u) ≤ (4)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h18 : (v + u + j) ≥ (5)
          · by_cases h19 : (q + u) ≤ (6)
            · by_cases h20 : (q + j) ≤ (7)
              · by_cases h21 : (v + u) ≥ (1)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h22 : (q + v + j) ≥ (9)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h23 : (q + u) ≤ (3)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h24 : (q + u + j) ≥ (9)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  by_cases h0 : (q + j) ≤ (1)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  by_cases h0 : (u + j) ≥ (8)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (7)
    · by_cases h2 : (u + j) ≥ (2)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + j) ≤ (0)
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + u + j) ≥ (2)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h5 : (v + u) ≤ (4)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_4 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  by_cases h0 : (u + j) ≤ (6)
  · by_cases h1 : (u) ≤ (4)
    · by_cases h2 : (j) ≤ (5)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,-1,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + u) ≤ (3)
    · refine ⟨1,-1,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_6 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  by_cases h0 : (j) ≤ (5)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_1_7 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 1)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_6_1 (q v u j : ℤ)
    (hc : CanonicalBlock 6 3 4 1 1 2 3 4 q v u j)
    : HasCarry 6 7 3 4 4 1 1 2 2 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_6_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_6_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_6_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_6_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_6_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_6_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_6_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_6_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  by_cases h0 : (u + j) ≥ (8)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (5)
    · by_cases h2 : (v + j) ≥ (2)
      · by_cases h3 : (v + u) ≥ (1)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v + u + j) ≥ (3)
      · by_cases h5 : (q + v + j) ≥ (2)
        · by_cases h6 : (q + v + u) ≥ (1)
          · by_cases h7 : (q + j) ≥ (1)
            · by_cases h8 : (q + u + j) ≥ (2)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,2,-1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_1 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  by_cases h0 : (u + j) ≥ (8)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (5)
    · by_cases h2 : (v + j) ≥ (2)
      · by_cases h3 : (q + u) ≤ (5)
        · by_cases h4 : (v + u) ≥ (1)
          · by_cases h5 : (q + j) ≤ (6)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h6 : (q + v + u + j) ≥ (3)
      · by_cases h7 : (u) ≤ (3)
        · by_cases h8 : (q + v + j) ≥ (2)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_2 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_3 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  by_cases h0 : (v + u + j) ≥ (5)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_5 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,2,-1,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_6_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_6_0 (q v u j : ℤ)
    (hc : CanonicalBlock 6 3 4 1 1 2 3 4 q v u j)
    (ht : TailBelow q v u j 1 1 1 6)
    : HasCarry 6 7 3 4 4 1 1 2 3 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_6_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_6_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_6_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_6_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_6_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_6_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_6_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_6_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_6 : Radices 6 7 43 154 668 3 4 4 1 1 2 := by
  constructor <;> decide

private theorem numeric_digits_6_1 : Digits 7 43 154 668 1 1 1 6 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_6_1 : ValidFixed 6 1 7 3 4 4 1 1 2 3 1 1 1 6 := by decide

private theorem numeric_digits_6_2 : Digits 7 43 154 668 2 2 3 5 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_6_2 : ValidFixed 6 2 7 3 4 4 1 1 2 6 2 2 3 5 := by decide

theorem exact_small_6 : g 6 6 = 2214 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 6 6 = [0,1,7,43,154,668] from A369818.small_6)
  have hA : Admissible 6 (positivePrefix 6 5) 2214 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_6 numeric_digits_6_1 numeric_valid_6_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_6 numeric_digits_6_2 numeric_valid_6_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_6 numeric_digits_6_1
    (U₀ := 3) (J₀ := 4) (P := 3) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_6_1
  · intro q v u j hc' ht; exact Or.inl (scover_6_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_6

end A369819
