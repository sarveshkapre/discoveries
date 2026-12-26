module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 9)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (v + u + j) ≥ (24)
  · by_cases h1 : (q + v) ≤ (8)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≤ (14)
      · by_cases h3 : (v + j) ≥ (18)
        · by_cases h4 : (q) ≤ (8)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (v + u + j) ≤ (26)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (j) ≤ (13)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q + u + j) ≥ (28)
        · by_cases h8 : (q + v + u + j) ≥ (29)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · omega
        · by_cases h9 : (q + v + u) ≥ (16)
          · by_cases h10 : (u + j) ≤ (24)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · omega
  · by_cases h11 : (u + j) ≥ (17)
    · by_cases h12 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h13 : (v + u) ≤ (13)
        · by_cases h14 : (u) ≤ (11)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h15 : (q + v + u) ≤ (8)
      · by_cases h16 : (v + u + j) ≥ (9)
        · by_cases h17 : (q + j) ≤ (16)
          · by_cases h18 : (v + u) ≥ (1)
            · by_cases h19 : (v + j) ≥ (2)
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
        · by_cases h20 : (q + j) ≤ (9)
          · by_cases h21 : (q + v + j) ≤ (9)
            · by_cases h22 : (q + u + j) ≤ (9)
              · by_cases h23 : (q + v + u + j) ≤ (9)
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h24 : (q + v + j) ≤ (9)
        · by_cases h25 : (u + j) ≥ (2)
          · by_cases h26 : (q + v) ≤ (8)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h27 : (q + u) ≤ (15)
              · by_cases h28 : (v + u + j) ≥ (9)
                · by_cases h29 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h30 : (v + j) ≤ (7)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · omega
        · by_cases h31 : (q + u + j) ≥ (12)
          · by_cases h32 : (v + u) ≤ (13)
            · by_cases h33 : (q + j) ≥ (9)
              · by_cases h34 : (u) ≤ (11)
                · by_cases h35 : (q + v + u + j) ≥ (14)
                  · by_cases h36 : (q + v + j) ≥ (11)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h37 : (v + j) ≤ (7)
                      · by_cases h38 : (q + u + j) ≥ (14)
                        · refine ⟨1,-1,1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨1,0,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h39 : (q + u) ≤ (15)
                · by_cases h40 : (v + u + j) ≥ (9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h41 : (q + v) ≥ (5)
              · by_cases h42 : (q + v + u + j) ≥ (21)
                · by_cases h43 : (q + v + u) ≥ (16)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h44 : (q + u) ≤ (15)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h45 : (q + v) ≥ (6)
            · by_cases h46 : (u) ≤ (4)
              · by_cases h47 : (u + j) ≤ (8)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 9)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 15 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (q + v + u) ≥ (16)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 9)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (q + j) ≤ (16)
  · by_cases h1 : (q) ≤ (8)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + j) ≥ (10)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h4 : (q + u + j) ≥ (12)
      · by_cases h5 : (v + u) ≤ (13)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h6 : (v + u + j) ≤ (26)
    · by_cases h7 : (v + u) ≤ (13)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h8 : (q + v) ≥ (13)
      · refine ⟨1,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 9)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (q) ≤ (8)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_4 (q v u j : ℤ)
    (qb : 10 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (v + u + j) ≤ (5)
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≤ (18)
    · by_cases h2 : (v + j) ≤ (7)
      · by_cases h3 : (v + u) ≤ (12)
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (u) ≥ (4)
      · by_cases h5 : (v + u) ≥ (5)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_5 (q v u j : ℤ)
    (qb : 10 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 15 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_6 (q v u j : ℤ)
    (qb : 10 ≤ q ∧ q ≤ 10)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_1_7 (q v u j : ℤ)
    (qb : 10 ≤ q ∧ q ≤ 10)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_15_1 (q v u j : ℤ)
    (hc : CanonicalBlock 15 8 10 2 3 13 7 8 q v u j)
    : HasCarry 15 16 8 (-8) 10 2 3 13 6 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_15_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_15_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_15_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_15_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_15_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_15_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_15_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_15_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (v + u + j) ≥ (24)
  · by_cases h1 : (q + v) ≤ (7)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + u) ≥ (16)
      · by_cases h3 : (u + j) ≤ (23)
        · by_cases h4 : (j) ≤ (12)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (q + u) ≥ (14)
          · by_cases h6 : (q + u + j) ≥ (28)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (v + j) ≥ (18)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h8 : (u + j) ≥ (17)
    · by_cases h9 : (q + v) ≤ (7)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h10 : (q + v + u) ≥ (16)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h11 : (v + u) ≤ (12)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + u + j) ≥ (9)
      · by_cases h13 : (q + u) ≤ (14)
        · by_cases h14 : (q + j) ≤ (15)
          · by_cases h15 : (v + j) ≥ (2)
            · by_cases h16 : (v + u) ≥ (1)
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
        · by_cases h17 : (v + j) ≤ (6)
          · by_cases h18 : (q + v + u) ≥ (16)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (q + v + j) ≥ (10)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h20 : (j) ≤ (4)
        · by_cases h21 : (q + v + u) ≥ (2)
          · by_cases h22 : (v + j) ≤ (6)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h23 : (q + u + j) ≤ (5)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h24 : (q + v + u) ≤ (7)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h25 : (q + v + j) ≥ (10)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (u + j) ≥ (17)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (8)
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
    · by_cases h4 : (q + v + u) ≤ (7)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (14)
        · by_cases h6 : (q + j) ≤ (15)
          · by_cases h7 : (v + u + j) ≥ (9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≤ (6)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + j) ≤ (6)
          · by_cases h10 : (q + v + u) ≥ (16)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (q + u + j) ≤ (22)
  · by_cases h1 : (v + u + j) ≥ (9)
    · by_cases h2 : (q + j) ≤ (15)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (6)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (v + u + j) ≤ (25)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (q + u + j) ≤ (22)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 15 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (q + v + u) ≥ (16)
  · by_cases h1 : (v + j) ≤ (6)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 15 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 15)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  by_cases h0 : (q + j) ≤ (15)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (16)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_15_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_15_0 (q v u j : ℤ)
    (hc : CanonicalBlock 15 8 10 2 3 13 7 8 q v u j)
    (ht : TailBelow q v u j 4 4 9 13)
    : HasCarry 15 16 8 (-8) 10 2 3 13 7 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_15_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_15_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_15_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_15_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_15_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_15_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_15_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_15_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_15 : Radices 15 16 241 2048 21023 8 (-8) 10 2 3 13 := by
  constructor <;> decide

private theorem numeric_digits_15_1 : Digits 16 241 2048 21023 4 4 9 13 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_15_1 : ValidFixed 15 1 16 8 (-8) 10 2 3 13 7 4 4 9 13 := by decide

private theorem numeric_digits_15_2 : Digits 16 241 2048 21023 9 0 12 2 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_15_2 : ValidFixed 15 2 16 8 (-8) 10 2 3 13 14 9 0 12 2 := by decide

theorem exact_small_15 : g 15 6 = 156474 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 15 6 = [0,1,16,241,2048,21023] from A369818.fifth_3 0)
  have hA : Admissible 15 (positivePrefix 15 5) 156474 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_15 numeric_digits_15_1 numeric_valid_15_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_15 numeric_digits_15_2 numeric_valid_15_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_15 numeric_digits_15_1
    (U₀ := 7) (J₀ := 8) (P := 7) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_15_1
  · intro q v u j hc' ht; exact Or.inl (scover_15_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_15

end A369819
