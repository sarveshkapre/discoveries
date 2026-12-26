module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 8)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (v + u + j) ≥ (23)
  · by_cases h1 : (q + v) ≤ (7)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (16)
      · by_cases h3 : (q + v + u) ≥ (14)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (u + j) ≥ (16)
    · by_cases h5 : (q + v) ≤ (7)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + u + j) ≤ (22)
        · by_cases h7 : (q + u) ≤ (14)
          · by_cases h8 : (q + j) ≤ (15)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h9 : (v + u) ≤ (11)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (v + j) ≥ (8)
          · by_cases h11 : (q + v + j) ≥ (16)
            · by_cases h12 : (v + u) ≥ (6)
              · by_cases h13 : (q + v + u) ≥ (14)
                · by_cases h14 : (v + u + j) ≥ (17)
                  · by_cases h15 : (q + v + u + j) ≥ (25)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h16 : (q + v + u + j) ≥ (25)
      · by_cases h17 : (v + j) ≥ (8)
        · by_cases h18 : (q + v + j) ≥ (16)
          · by_cases h19 : (v + u) ≥ (6)
            · by_cases h20 : (q + v + u) ≥ (14)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h21 : (q + v + u) ≤ (7)
        · by_cases h22 : (q + j) ≤ (8)
          · by_cases h23 : (u + j) ≤ (8)
            · by_cases h24 : (q + u + j) ≤ (8)
              · by_cases h25 : (v + j) ≤ (8)
                · by_cases h26 : (q + v + j) ≤ (8)
                  · by_cases h27 : (v + u + j) ≤ (8)
                    · by_cases h28 : (q + v + u + j) ≤ (8)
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
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h29 : (q + v + j) ≤ (8)
          · by_cases h30 : (u + j) ≥ (2)
            · by_cases h31 : (q + v) ≤ (7)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h32 : (q + u) ≤ (14)
                · by_cases h33 : (v + u + j) ≥ (9)
                  · by_cases h34 : (q + v + u) ≥ (15)
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h35 : (v + u + j) ≥ (9)
            · by_cases h36 : (q + u) ≤ (14)
              · by_cases h37 : (q + j) ≤ (15)
                · by_cases h38 : (q) ≤ (7)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h39 : (u + j) ≤ (12)
                    · by_cases h40 : (v + u + j) ≤ (15)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨2,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h41 : (q + v + u + j) ≥ (18)
                  · by_cases h42 : (q + v + j) ≥ (17)
                    · refine ⟨1,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h43 : (q + v + u + j) ≥ (18)
                · by_cases h44 : (q + u + j) ≥ (16)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 8)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (18)
  · by_cases h1 : (q + u + j) ≥ (16)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 8)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (u + j) ≥ (16)
  · by_cases h1 : (q + v) ≤ (7)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≥ (14)
      · by_cases h3 : (v + u) ≤ (11)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + v + u) ≥ (14)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h5 : (q + j) ≤ (6)
    · by_cases h6 : (q + u) ≤ (7)
      · by_cases h7 : (q + u + j) ≤ (7)
        · refine ⟨0,2,-1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h8 : (u) ≤ (2)
      · by_cases h9 : (u + j) ≤ (12)
        · by_cases h10 : (q + v + j) ≥ (16)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h11 : (v + j) ≤ (13)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h12 : (q + j) ≥ (14)
          · by_cases h13 : (q + u + j) ≥ (15)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h14 : (q + j) ≤ (15)
        · by_cases h15 : (q) ≤ (7)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h16 : (v + j) ≥ (8)
            · by_cases h17 : (q + u + j) ≤ (20)
              · refine ⟨1,2,-1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 8)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (q) ≤ (7)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + j) ≤ (13)
    · by_cases h2 : (q + u + j) ≥ (16)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,-1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_4 (q v u j : ℤ)
    (qb : 9 ≤ q ∧ q ≤ 9)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (v + u + j) ≥ (17)
  · by_cases h1 : (v + j) ≥ (8)
    · by_cases h2 : (v + u) ≥ (6)
      · by_cases h3 : (q + u + j) ≤ (35)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h4 : (q + u + j) ≥ (16)
    · by_cases h5 : (v + u) ≤ (10)
      · by_cases h6 : (v + j) ≤ (13)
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
theorem sbox_14_1_5 (q v u j : ℤ)
    (qb : 9 ≤ q ∧ q ≤ 9)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_1_6 (q v u j : ℤ)
    (qb : 9 ≤ q ∧ q ≤ 9)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  by_cases h0 : (v + j) ≥ (8)
  · by_cases h1 : (q + u + j) ≤ (20)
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
theorem sbox_14_1_7 (q v u j : ℤ)
    (qb : 9 ≤ q ∧ q ≤ 9)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_14_1 (q v u j : ℤ)
    (hc : CanonicalBlock 14 7 9 3 2 3 7 8 q v u j)
    : HasCarry 14 15 7 8 9 3 2 3 6 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_14_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_14_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_14_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_14_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_14_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_14_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_14_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_14_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (u + j) ≥ (16)
  · by_cases h1 : (q + v) ≤ (6)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (16)
      · by_cases h3 : (q + v + u) ≥ (14)
        · by_cases h4 : (q + v + u + j) ≥ (25)
          · by_cases h5 : (u + j) ≤ (26)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h6 : (v + j) ≥ (17)
          · by_cases h7 : (v + u + j) ≥ (23)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (q + u) ≤ (5)
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (q + j) ≤ (14)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h10 : (q + u) ≥ (12)
        · by_cases h11 : (v + j) ≤ (12)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h12 : (v + u + j) ≥ (9)
    · by_cases h13 : (q + u) ≤ (13)
      · by_cases h14 : (q + j) ≤ (14)
        · by_cases h15 : (v + j) ≥ (2)
          · by_cases h16 : (v + u) ≥ (1)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h17 : (q + v + u + j) ≥ (18)
          · by_cases h18 : (q + v + j) ≥ (17)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h19 : (q + v + u + j) ≥ (18)
        · by_cases h20 : (q + u + j) ≥ (16)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h21 : (v + u) ≥ (16)
            · by_cases h22 : (v + u + j) ≥ (17)
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h23 : (q + v + u + j) ≥ (4)
      · by_cases h24 : (q + v + j) ≥ (2)
        · by_cases h25 : (q + v + u) ≥ (1)
          · by_cases h26 : (q + u + j) ≥ (1)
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
theorem sbox_14_0_1 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (u + j) ≥ (16)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (7)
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
    · by_cases h4 : (v + u + j) ≥ (9)
      · by_cases h5 : (q + j) ≤ (14)
        · by_cases h6 : (v + u) ≥ (1)
          · refine ⟨0,1,0,0,?_⟩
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

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_2 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_3 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (v + u + j) ≥ (9)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (q + j) ≤ (0)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + u + j) ≥ (18)
    · by_cases h2 : (v + u + j) ≥ (17)
      · refine ⟨0,2,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  by_cases h0 : (q + j) ≤ (14)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u) ≤ (10)
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_14_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_14_0 (q v u j : ℤ)
    (hc : CanonicalBlock 14 7 9 3 2 3 7 8 q v u j)
    (ht : TailBelow q v u j 3 1 3 12)
    : HasCarry 14 15 7 8 9 3 2 3 7 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_14_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_14_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_14_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_14_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_14_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_14_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_14_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_14_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_14 : Radices 14 15 211 1590 14976 7 8 9 3 2 3 := by
  constructor <;> decide

private theorem numeric_digits_14_1 : Digits 15 211 1590 14976 3 1 3 12 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_14_1 : ValidFixed 14 1 15 7 8 9 3 2 3 7 3 1 3 12 := by decide

private theorem numeric_digits_14_2 : Digits 15 211 1590 14976 6 2 7 9 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_14_2 : ValidFixed 14 2 15 7 8 9 3 2 3 14 6 2 7 9 := by decide

theorem exact_small_14 : g 14 6 = 109870 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 14 6 = [0,1,15,211,1590,14976] from A369818.fifth_2 0)
  have hA : Admissible 14 (positivePrefix 14 5) 109870 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_14 numeric_digits_14_1 numeric_valid_14_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_14 numeric_digits_14_2 numeric_valid_14_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_14 numeric_digits_14_1
    (U₀ := 7) (J₀ := 8) (P := 7) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_14_1
  · intro q v u j hc' ht; exact Or.inl (scover_14_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_14

end A369819
