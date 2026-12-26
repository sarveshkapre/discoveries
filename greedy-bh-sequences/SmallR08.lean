module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  by_cases h0 : (v + u + j) ≥ (14)
  · by_cases h1 : (q + v) ≤ (4)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (10)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h3 : (q + u + j) ≤ (6)
    · by_cases h4 : (q + j) ≤ (0)
      · by_cases h5 : (v + u) ≥ (2)
        · by_cases h6 : (q + u + j) ≤ (5)
          · refine ⟨0,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (v + u + j) ≥ (6)
        · by_cases h8 : (v + u) ≥ (1)
          · by_cases h9 : (v + j) ≥ (2)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (q + v + u + j) ≥ (3)
          · by_cases h11 : (q + v + u) ≥ (1)
            · by_cases h12 : (q + v + j) ≥ (2)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,-1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h13 : (q + u + j) ≤ (13)
      · by_cases h14 : (q + u) ≤ (8)
        · by_cases h15 : (q + j) ≤ (9)
          · by_cases h16 : (v + u + j) ≥ (6)
            · by_cases h17 : (v + j) ≥ (2)
              · by_cases h18 : (v + u) ≥ (1)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (q + v + j) ≥ (11)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h20 : (q + u) ≥ (3)
              · refine ⟨1,-1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h21 : (q + v + u + j) ≥ (11)
          · by_cases h22 : (q + u + j) ≥ (10)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h23 : (q + v) ≤ (4)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h24 : (q + v) ≤ (4)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h25 : (v + j) ≥ (6)
          · by_cases h26 : (q + v + j) ≥ (10)
            · by_cases h27 : (v + u) ≥ (4)
              · by_cases h28 : (q + v + u) ≥ (8)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  by_cases h0 : (q + j) ≤ (1)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + u + j) ≥ (11)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  by_cases h0 : (u + j) ≥ (10)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (9)
    · by_cases h2 : (u + j) ≥ (2)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u + j) ≥ (1)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h4 : (v + u) ≤ (6)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_4 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  by_cases h0 : (v + u + j) ≥ (11)
  · by_cases h1 : (v + j) ≥ (6)
    · by_cases h2 : (v + u) ≥ (4)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (q + u + j) ≥ (10)
    · by_cases h4 : (v + u) ≤ (5)
      · by_cases h5 : (q + j) ≥ (6)
        · by_cases h6 : (v + j) ≤ (8)
          · refine ⟨1,-1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_5 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_6 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  by_cases h0 : (v + j) ≥ (6)
  · refine ⟨1,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_1_7 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 1)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_8_1 (q v u j : ℤ)
    (hc : CanonicalBlock 8 4 5 2 1 2 4 5 q v u j)
    : HasCarry 8 9 4 5 5 2 1 2 3 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_8_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_8_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_8_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_8_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_8_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_8_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_8_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_8_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (u + j) ≥ (10)
  · by_cases h1 : (q + v) ≤ (3)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (10)
      · by_cases h3 : (q + v + u) ≥ (8)
        · by_cases h4 : (q + v + u + j) ≥ (15)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (q + j) ≤ (8)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h6 : (v + u + j) ≥ (14)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h7 : (q + u) ≤ (7)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h8 : (v + j) ≤ (7)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h9 : (v + u + j) ≥ (6)
    · by_cases h10 : (v + j) ≥ (2)
      · by_cases h11 : (q + u) ≤ (7)
        · by_cases h12 : (v + u) ≥ (1)
          · by_cases h13 : (q + j) ≤ (8)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h14 : (q + v + j) ≥ (11)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h15 : (q + u + j) ≥ (10)
          · by_cases h16 : (q + v + u + j) ≥ (11)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h17 : (q + v) ≤ (3)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h18 : (v + u + j) ≥ (11)
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h19 : (q + v + u + j) ≥ (3)
      · by_cases h20 : (q + v + j) ≥ (2)
        · by_cases h21 : (q + v + u) ≥ (1)
          · by_cases h22 : (q + u + j) ≥ (1)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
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
theorem sbox_8_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (u + j) ≥ (10)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (4)
    · by_cases h2 : (u + j) ≥ (2)
      · by_cases h3 : (u) ≥ (1)
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + u) ≤ (3)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (7)
        · by_cases h6 : (q + j) ≤ (8)
          · by_cases h7 : (v + u + j) ≥ (6)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,-1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (j) ≤ (5)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (q + v) ≤ (3)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,2,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · by_cases h1 : (q + j) ≤ (8)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + u) ≤ (5)
      · refine ⟨0,2,-1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
  · refine ⟨0,2,-1,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_8_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_8_0 (q v u j : ℤ)
    (hc : CanonicalBlock 8 4 5 2 1 2 4 5 q v u j)
    (ht : TailBelow q v u j 2 1 1 7)
    : HasCarry 8 9 4 5 5 2 1 2 4 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_8_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_8_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_8_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_8_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_8_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_8_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_8_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_8_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_8 : Radices 8 9 73 333 1822 4 5 5 2 1 2 := by
  constructor <;> decide

private theorem numeric_digits_8_1 : Digits 9 73 333 1822 2 1 1 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_8_1 : ValidFixed 8 1 9 4 5 5 2 1 2 4 2 1 1 7 := by decide

private theorem numeric_digits_8_2 : Digits 9 73 333 1822 4 2 3 5 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_8_2 : ValidFixed 8 2 9 4 5 5 2 1 2 8 4 2 3 5 := by decide

theorem exact_small_8 : g 8 6 = 8043 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 8 6 = [0,1,9,73,333,1822] from A369818.small_8)
  have hA : Admissible 8 (positivePrefix 8 5) 8043 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_8 numeric_digits_8_1 numeric_valid_8_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_8 numeric_digits_8_2 numeric_valid_8_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_8 numeric_digits_8_1
    (U₀ := 4) (J₀ := 5) (P := 4) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_8_1
  · intro q v u j hc' ht; exact Or.inl (scover_8_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_8

end A369819
