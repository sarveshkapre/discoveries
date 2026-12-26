module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (45)
  · by_cases h1 : (u + j) ≤ (37)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (42)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (43)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (v + u + j) ≥ (32)
    · by_cases h5 : (q + v) ≤ (9)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + v + j) ≥ (22)
        · by_cases h7 : (q + v + u) ≥ (20)
          · by_cases h8 : (q + v + u + j) ≥ (35)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h9 : (q + v + u + j) ≥ (35)
      · by_cases h10 : (v + j) ≥ (10)
        · by_cases h11 : (q + v + j) ≥ (22)
          · by_cases h12 : (v + u) ≥ (8)
            · by_cases h13 : (q + v + u) ≥ (20)
              · by_cases h14 : (q + v) ≥ (7)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h15 : (u) ≤ (11)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (j) ≤ (14)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h17 : (q + v + u + j) ≥ (25)
        · by_cases h18 : (q + u) ≤ (19)
          · by_cases h19 : (q + j) ≤ (20)
            · by_cases h20 : (q + u + j) ≤ (30)
              · by_cases h21 : (q) ≤ (9)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (v + u + j) ≤ (20)
                  · by_cases h23 : (u + j) ≤ (16)
                    · by_cases h24 : (v + u) ≤ (16)
                      · by_cases h25 : (v + j) ≤ (17)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨1,1,-1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h26 : (v) ≤ (2)
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h27 : (q + u) ≥ (17)
                    · refine ⟨1,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h28 : (q + j) ≥ (19)
                      · refine ⟨1,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h29 : (q + v) ≤ (9)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h30 : (u) ≤ (11)
              · by_cases h31 : (q + v + j) ≥ (23)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h32 : (v + j) ≤ (17)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h33 : (u + j) ≥ (22)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h34 : (q + u + j) ≥ (22)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h35 : (u + j) ≤ (17)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h36 : (v + u) ≥ (22)
                · by_cases h37 : (v + u + j) ≥ (23)
                  · refine ⟨0,2,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h38 : (u + j) ≥ (22)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h39 : (v + u) ≤ (16)
            · by_cases h40 : (j) ≤ (13)
              · by_cases h41 : (v + j) ≤ (17)
                · by_cases h42 : (u + j) ≤ (16)
                  · by_cases h43 : (q + v + u + j) ≥ (5)
                    · by_cases h44 : (u) ≤ (12)
                      · by_cases h45 : (v + u + j) ≤ (20)
                        · by_cases h46 : (q + v + j) ≥ (2)
                          · by_cases h47 : (q + v + u) ≥ (1)
                            · by_cases h48 : (q + u + j) ≥ (1)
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
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · by_cases h49 : (q + v) ≤ (9)
                        · by_cases h50 : (q + v + j) ≤ (10)
                          · refine ⟨0,0,1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨1,1,0,-1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨1,1,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · refine ⟨0,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h51 : (q + u) ≤ (19)
                    · by_cases h52 : (v + j) ≥ (2)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h53 : (q + v + j) ≤ (10)
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h54 : (q + u) ≤ (9)
                · by_cases h55 : (v + u) ≤ (9)
                  · by_cases h56 : (q + v + u) ≤ (9)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h57 : (q + j) ≤ (20)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h58 : (q + v) ≤ (9)
              · by_cases h59 : (v + j) ≤ (10)
                · by_cases h60 : (q + v + j) ≤ (10)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h61 : (q + u) ≤ (19)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 20 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (25)
  · by_cases h1 : (q + u + j) ≥ (22)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 12)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35)
  · by_cases h1 : (q + v + u) ≥ (20)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≤ (20)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u) ≤ (15)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (25)
    · by_cases h5 : (q + j) ≤ (20)
      · by_cases h6 : (q) ≤ (9)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h7 : (q + v + u) ≥ (21)
          · by_cases h8 : (q + v + j) ≥ (21)
            · by_cases h9 : (v + u + j) ≥ (14)
              · refine ⟨1,2,-1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h10 : (v + j) ≤ (17)
      · by_cases h11 : (v + u + j) ≤ (20)
        · by_cases h12 : (v + u) ≤ (16)
          · by_cases h13 : (q + u + j) ≥ (1)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 12)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (q + u + j) ≥ (22)
  · by_cases h1 : (v + u + j) ≥ (23)
    · by_cases h2 : (q + v + u + j) ≥ (35)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u) ≥ (17)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h4 : (q) ≤ (9)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_4 (q v u j : ℤ)
    (qb : 13 ≤ q ∧ q ≤ 13)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (v + u + j) ≥ (23)
  · by_cases h1 : (v + j) ≥ (10)
    · by_cases h2 : (v + u) ≥ (8)
      · by_cases h3 : (q + u + j) ≤ (49)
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
  · by_cases h4 : (q + u + j) ≥ (22)
    · by_cases h5 : (v + u) ≤ (14)
      · by_cases h6 : (v + j) ≤ (17)
        · by_cases h7 : (v) ≤ (2)
          · refine ⟨1,-1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h8 : (v + j) ≥ (10)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h9 : (u + j) ≤ (16)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,1,0,?_⟩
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
theorem sbox_20_1_5 (q v u j : ℤ)
    (qb : 13 ≤ q ∧ q ≤ 13)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 20 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_6 (q v u j : ℤ)
    (qb : 13 ≤ q ∧ q ≤ 13)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  by_cases h0 : (q + u + j) ≤ (28)
  · by_cases h1 : (v + j) ≥ (10)
    · by_cases h2 : (q + u) ≤ (14)
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_1_7 (q v u j : ℤ)
    (qb : 13 ≤ q ∧ q ≤ 13)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_20_1 (q v u j : ℤ)
    (hc : CanonicalBlock 20 10 13 4 3 4 10 11 q v u j)
    : HasCarry 20 21 10 11 13 4 3 4 10 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_20_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_20_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_20_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_20_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_20_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_20_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_20_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_20_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (v + u + j) ≥ (32)
  · by_cases h1 : (q + v) ≤ (8)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (11)
      · by_cases h3 : (v + u) ≥ (20)
        · by_cases h4 : (q + j) ≤ (20)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (u + j) ≤ (36)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (v + j) ≥ (23)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (v + j) ≥ (23)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h8 : (q + v + u + j) ≥ (25)
    · by_cases h9 : (q + u + j) ≤ (29)
      · by_cases h10 : (q + u) ≤ (18)
        · by_cases h11 : (q + j) ≤ (19)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q + v + j) ≥ (23)
            · by_cases h13 : (q + u + j) ≥ (21)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h14 : (u + j) ≥ (22)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h15 : (q + u + j) ≥ (22)
          · by_cases h16 : (q + v + u) ≥ (20)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h17 : (v + u) ≥ (22)
            · refine ⟨0,2,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h18 : (v + u + j) ≥ (12)
      · by_cases h19 : (q + u) ≤ (18)
        · by_cases h20 : (q + j) ≤ (19)
          · by_cases h21 : (v + j) ≥ (2)
            · by_cases h22 : (v + u) ≥ (1)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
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
      · by_cases h23 : (q + v + u + j) ≥ (5)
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
theorem sbox_20_0_1 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (u + j) ≥ (22)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (9)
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
    · by_cases h4 : (q + v + u) ≤ (8)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_2 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_3 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (v + u + j) ≥ (12)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 20 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (25)
  · refine ⟨0,2,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 20 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  by_cases h0 : (q + j) ≤ (19)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≤ (7)
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_20_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_20_0 (q v u j : ℤ)
    (hc : CanonicalBlock 20 10 13 4 3 4 10 11 q v u j)
    (ht : TailBelow q v u j 3 2 4 17)
    : HasCarry 20 21 10 11 13 4 3 4 11 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_20_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_20_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_20_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_20_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_20_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_20_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_20_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_20_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_20 : Radices 20 21 421 4431 59354 10 11 13 4 3 4 := by
  constructor <;> decide

private theorem numeric_digits_20_1 : Digits 21 421 4431 59354 3 2 4 17 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_20_1 : ValidFixed 20 1 21 10 11 13 4 3 4 11 3 2 4 17 := by decide

private theorem numeric_digits_20_2 : Digits 21 421 4431 59354 6 4 9 13 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_20_2 : ValidFixed 20 2 21 10 11 13 4 3 4 22 6 4 9 13 := by decide

theorem exact_small_20 : g 20 6 = 667130 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 20 6 = [0,1,21,421,4431,59354] from A369818.fifth_2 1)
  have hA : Admissible 20 (positivePrefix 20 5) 667130 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_20 numeric_digits_20_1 numeric_valid_20_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_20 numeric_digits_20_2 numeric_valid_20_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_20 numeric_digits_20_1
    (U₀ := 10) (J₀ := 11) (P := 11) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_20_1
  · intro q v u j hc' ht; exact Or.inl (scover_20_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_20

end A369819
