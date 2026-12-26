module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (29)
  · by_cases h1 : (q + v) ≥ (5)
    · by_cases h2 : (v + j) ≥ (8)
      · by_cases h3 : (q + v + j) ≥ (18)
        · by_cases h4 : (v + u) ≥ (6)
          · by_cases h5 : (q + v + u) ≥ (16)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h6 : (v + u) ≤ (12)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h7 : (q + v) ≤ (8)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h8 : (q + u) ≥ (15)
          · by_cases h9 : (v + j) ≤ (14)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h10 : (q + v) ≤ (8)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h11 : (v + u + j) ≥ (26)
    · by_cases h12 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h13 : (q + u) ≤ (16)
        · by_cases h14 : (q + j) ≤ (17)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h15 : (q + v + u + j) ≥ (21)
      · by_cases h16 : (q + u) ≤ (16)
        · by_cases h17 : (q + j) ≤ (17)
          · by_cases h18 : (q + u + j) ≤ (25)
            · by_cases h19 : (q) ≤ (8)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h20 : (v + u + j) ≤ (17)
                · by_cases h21 : (v + u) ≤ (13)
                  · by_cases h22 : (v + j) ≤ (14)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,1,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h23 : (u) ≤ (3)
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h24 : (q + u) ≥ (15)
                    · refine ⟨1,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
            · by_cases h25 : (q + v) ≤ (8)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h26 : (q + v + j) ≥ (19)
            · by_cases h27 : (q + u + j) ≥ (19)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h28 : (q + v) ≥ (6)
                · by_cases h29 : (u + j) ≤ (15)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h30 : (q + u) ≥ (7)
              · by_cases h31 : (v + j) ≤ (14)
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h32 : (q + u + j) ≥ (20)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h33 : (q + v) ≥ (5)
            · by_cases h34 : (u + j) ≤ (16)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h35 : (u + j) ≥ (18)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h36 : (v + u) ≤ (13)
          · by_cases h37 : (v + j) ≤ (14)
            · by_cases h38 : (q + v + u + j) ≥ (5)
              · by_cases h39 : (q + u + j) ≥ (3)
                · by_cases h40 : (v + u + j) ≤ (17)
                  · by_cases h41 : (u) ≤ (11)
                    · by_cases h42 : (j) ≤ (12)
                      · by_cases h43 : (q + v + j) ≥ (2)
                        · by_cases h44 : (u + j) ≤ (15)
                          · by_cases h45 : (q + v + u) ≥ (1)
                            · refine ⟨1,0,0,0,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨0,0,0,1,?_⟩
                              unfold CarryBudget mass
                              omega
                          · refine ⟨0,1,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h46 : (q + j) ≤ (17)
              · by_cases h47 : (v + u) ≥ (1)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h48 : (q + v) ≤ (8)
            · by_cases h49 : (v + j) ≤ (9)
              · by_cases h50 : (q + v + j) ≤ (9)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h51 : (q + u) ≤ (16)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 16 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (q + v) ≥ (5)
  · refine ⟨1,1,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (29)
  · by_cases h1 : (q + v + u) ≥ (16)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (17)
    · by_cases h3 : (v + j) ≤ (14)
      · by_cases h4 : (q + u + j) ≥ (3)
        · by_cases h5 : (v + u) ≤ (13)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h6 : (q + v + u) ≥ (17)
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨0,2,-1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (q + v + j) ≥ (18)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q + v) ≤ (8)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + j) ≤ (17)
        · by_cases h10 : (q) ≤ (8)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h11 : (q + u + j) ≥ (19)
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (u + j) ≤ (15)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (j) ≤ (4)
  · by_cases h1 : (q + v + u) ≥ (17)
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≥ (15)
    · by_cases h3 : (q + v + u + j) ≥ (29)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_4 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (v + u + j) ≥ (19)
  · by_cases h1 : (v + j) ≥ (8)
    · by_cases h2 : (v + u) ≥ (6)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (q + u + j) ≥ (20)
    · by_cases h4 : (v + u) ≤ (11)
      · by_cases h5 : (v + j) ≤ (14)
        · refine ⟨1,-1,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_5 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 16 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_6 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  by_cases h0 : (v + j) ≥ (8)
  · by_cases h1 : (q + u + j) ≤ (25)
    · refine ⟨1,1,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_1_7 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_16_1 (q v u j : ℤ)
    (hc : CanonicalBlock 16 8 11 2 3 4 8 9 q v u j)
    : HasCarry 16 17 8 9 11 2 3 4 7 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_16_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_16_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_16_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_16_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_16_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_16_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_16_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_16_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  by_cases h0 : (u + j) ≥ (18)
  · by_cases h1 : (q + v) ≤ (7)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (18)
      · by_cases h3 : (q + v + u) ≥ (16)
        · by_cases h4 : (q + v + u + j) ≥ (29)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (v + j) ≥ (19)
          · by_cases h6 : (v + u + j) ≥ (26)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h7 : (q + u) ≤ (6)
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h8 : (q + u) ≤ (15)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h9 : (v + u + j) ≥ (26)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,0,-1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h10 : (v + u + j) ≥ (10)
    · by_cases h11 : (q + u) ≤ (15)
      · by_cases h12 : (q + j) ≤ (16)
        · by_cases h13 : (v + j) ≥ (2)
          · by_cases h14 : (v + u) ≥ (1)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h15 : (q + v + u + j) ≥ (21)
          · by_cases h16 : (v + j) ≥ (19)
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h17 : (q + v) ≥ (5)
        · by_cases h18 : (u + j) ≤ (15)
          · refine ⟨1,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h19 : (v + u) ≥ (18)
            · refine ⟨0,2,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h20 : (q + v + u + j) ≥ (5)
      · by_cases h21 : (q + u + j) ≥ (3)
        · by_cases h22 : (q + v + j) ≥ (2)
          · by_cases h23 : (q + v + u) ≥ (1)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,2,-1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_1 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  by_cases h0 : (u + j) ≥ (18)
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
      · by_cases h5 : (q + u) ≤ (15)
        · by_cases h6 : (q + j) ≤ (16)
          · by_cases h7 : (v + u + j) ≥ (10)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_2 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  by_cases h0 : (u + j) ≥ (18)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (10)
    · by_cases h2 : (q + j) ≤ (16)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≤ (7)
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_3 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 7)
    (ub : 16 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  by_cases h0 : (q + j) ≤ (0)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v) ≤ (7)
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 16 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  by_cases h0 : (q + j) ≤ (16)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (18)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_16_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 8 ≤ v ∧ v ≤ 8)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_16_0 (q v u j : ℤ)
    (hc : CanonicalBlock 16 8 11 2 3 4 8 9 q v u j)
    (ht : TailBelow q v u j 3 3 13 3)
    : HasCarry 16 17 8 9 11 2 3 4 8 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_16_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_16_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_16_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_16_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_16_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_16_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_16_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_16_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_16 : Radices 16 17 273 2329 26220 8 9 11 2 3 4 := by
  constructor <;> decide

private theorem numeric_digits_16_1 : Digits 17 273 2329 26220 3 3 13 3 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_16_1 : ValidFixed 16 1 17 8 9 11 2 3 4 8 3 3 13 3 := by decide

private theorem numeric_digits_16_2 : Digits 17 273 2329 26220 6 7 10 5 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_16_2 : ValidFixed 16 2 17 8 9 11 2 3 4 16 6 7 10 5 := by decide

theorem exact_small_16 : g 16 6 = 217790 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 16 6 = [0,1,17,273,2329,26220] from A369818.fifth_4 0)
  have hA : Admissible 16 (positivePrefix 16 5) 217790 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_16 numeric_digits_16_1 numeric_valid_16_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_16 numeric_digits_16_2 numeric_valid_16_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_16 numeric_digits_16_1
    (U₀ := 8) (J₀ := 9) (P := 8) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_16_1
  · intro q v u j hc' ht; exact Or.inl (scover_16_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_16

end A369819
