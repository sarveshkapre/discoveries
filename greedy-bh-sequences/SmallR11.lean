module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  by_cases h0 : (v + u + j) ≥ (18)
  · by_cases h1 : (q + v) ≤ (6)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + u) ≥ (12)
      · by_cases h3 : (u) ≥ (6)
        · by_cases h4 : (v + u) ≥ (11)
          · by_cases h5 : (q + j) ≤ (13)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h6 : (q + u) ≥ (10)
              · by_cases h7 : (q + u + j) ≥ (21)
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h8 : (q + u) ≤ (10)
            · by_cases h9 : (v + j) ≥ (14)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h10 : (q + u + j) ≥ (21)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h11 : (v + u + j) ≤ (20)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q + u) ≤ (10)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h13 : (q + v + u) ≤ (6)
    · by_cases h14 : (v + u + j) ≥ (7)
      · by_cases h15 : (q + j) ≤ (12)
        · by_cases h16 : (v + u) ≥ (1)
          · by_cases h17 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h18 : (q + v + u) ≥ (2)
        · by_cases h19 : (j) ≤ (4)
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h20 : (q + u + j) ≤ (17)
      · by_cases h21 : (v + u + j) ≥ (7)
        · by_cases h22 : (q + u) ≤ (11)
          · by_cases h23 : (q + j) ≤ (12)
            · by_cases h24 : (v + j) ≥ (2)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h25 : (v + j) ≤ (6)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h26 : (j) ≤ (4)
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h27 : (q + v) ≤ (6)
        · by_cases h28 : (j) ≥ (3)
          · by_cases h29 : (u + j) ≥ (13)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h30 : (u) ≤ (8)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h31 : (v + u) ≤ (10)
          · by_cases h32 : (u) ≤ (8)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  by_cases h0 : (q + v + u) ≥ (12)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  by_cases h0 : (q + j) ≤ (12)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (20)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_4 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  by_cases h0 : (v + u + j) ≤ (5)
  · by_cases h1 : (v + u) ≤ (3)
    · refine ⟨2,-1,0,-2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (14)
    · by_cases h3 : (v + j) ≤ (6)
      · by_cases h4 : (v + u) ≤ (9)
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_5 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_6 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_1_7 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_11_1 (q v u j : ℤ)
    (hc : CanonicalBlock 11 6 7 2 2 10 5 6 q v u j)
    : HasCarry 11 12 6 (-6) 7 2 2 10 4 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_11_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_11_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_11_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_11_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_11_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_11_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_11_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_11_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (u + j) ≥ (13)
  · by_cases h1 : (q + v) ≤ (5)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + u) ≥ (12)
      · by_cases h3 : (u + j) ≤ (17)
        · by_cases h4 : (j) ≤ (9)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (q + j) ≤ (12)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h6 : (q + u) ≤ (9)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h7 : (v + j) ≥ (14)
        · by_cases h8 : (v + u + j) ≥ (18)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h9 : (v + u + j) ≥ (7)
    · by_cases h10 : (q + u) ≤ (10)
      · by_cases h11 : (q + j) ≤ (11)
        · by_cases h12 : (v + j) ≥ (2)
          · by_cases h13 : (v + u) ≥ (1)
            · refine ⟨0,1,0,1,?_⟩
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
      · by_cases h14 : (v + j) ≤ (5)
        · by_cases h15 : (q + v + u) ≥ (12)
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h16 : (q + v + j) ≥ (8)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h17 : (j) ≤ (3)
      · by_cases h18 : (q + v + u) ≥ (2)
        · by_cases h19 : (v + j) ≤ (5)
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h20 : (q + j) ≤ (3)
            · refine ⟨0,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h21 : (q + v + u) ≤ (5)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_1 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (u + j) ≥ (13)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (6)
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
    · by_cases h4 : (q + v + u) ≤ (5)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (10)
        · by_cases h6 : (q + j) ≤ (11)
          · by_cases h7 : (v + u + j) ≥ (7)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h8 : (q + v + u) ≥ (12)
          · by_cases h9 : (v + j) ≤ (5)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_2 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (q + u + j) ≤ (16)
  · by_cases h1 : (v + u + j) ≥ (7)
    · by_cases h2 : (q + j) ≤ (11)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (5)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (v + u + j) ≤ (19)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_3 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (q + u + j) ≤ (16)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (q + v + u) ≥ (12)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  by_cases h0 : (q + j) ≤ (11)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (12)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_11_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_11_0 (q v u j : ℤ)
    (hc : CanonicalBlock 11 6 7 2 2 10 5 6 q v u j)
    (ht : TailBelow q v u j 3 3 7 10)
    : HasCarry 11 12 6 (-6) 7 2 2 10 5 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_11_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_11_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_11_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_11_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_11_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_11_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_11_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_11_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_11 : Radices 11 12 133 864 6348 6 (-6) 7 2 2 10 := by
  constructor <;> decide

private theorem numeric_digits_11_1 : Digits 12 133 864 6348 3 3 7 10 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_11_1 : ValidFixed 11 1 12 6 (-6) 7 2 2 10 5 3 3 7 10 := by decide

private theorem numeric_digits_11_2 : Digits 12 133 864 6348 7 0 10 2 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_11_2 : ValidFixed 11 2 12 6 (-6) 7 2 2 10 10 7 0 10 2 := by decide

theorem exact_small_11 : g 11 6 = 34825 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 11 6 = [0,1,12,133,864,6348] from A369818.small_11)
  have hA : Admissible 11 (positivePrefix 11 5) 34825 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_11 numeric_digits_11_1 numeric_valid_11_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_11 numeric_digits_11_2 numeric_valid_11_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_11 numeric_digits_11_1
    (U₀ := 5) (J₀ := 6) (P := 5) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_11_1
  · intro q v u j hc' ht; exact Or.inl (scover_11_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_11

end A369819
