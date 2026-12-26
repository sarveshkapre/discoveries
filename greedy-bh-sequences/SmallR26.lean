module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_26_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (58)
  · by_cases h1 : (u + j) ≤ (48)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (54)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (55)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (v + u + j) ≥ (41)
    · by_cases h5 : (q + v) ≤ (12)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + v + j) ≥ (28)
        · by_cases h7 : (q + v + u) ≥ (26)
          · by_cases h8 : (q + v + u + j) ≥ (45)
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
    · by_cases h9 : (q + v + u + j) ≥ (45)
      · by_cases h10 : (v + j) ≥ (12)
        · by_cases h11 : (q + v + j) ≥ (28)
          · by_cases h12 : (v + u) ≥ (10)
            · by_cases h13 : (q + v + u) ≥ (26)
              · by_cases h14 : (q + v) ≥ (9)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h15 : (u) ≤ (15)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (j) ≤ (18)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h17 : (q + v + u + j) ≥ (32)
        · by_cases h18 : (q + u) ≤ (25)
          · by_cases h19 : (q + j) ≤ (26)
            · by_cases h20 : (q + u + j) ≤ (39)
              · by_cases h21 : (q) ≤ (12)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (v + u + j) ≤ (26)
                  · by_cases h23 : (u + j) ≤ (21)
                    · by_cases h24 : (v + u) ≤ (21)
                      · by_cases h25 : (v + j) ≤ (22)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨1,1,-1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h26 : (v) ≤ (3)
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h27 : (q + u) ≥ (22)
                    · refine ⟨1,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h28 : (q + j) ≥ (24)
                      · refine ⟨1,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h29 : (q + v) ≤ (12)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h30 : (u) ≤ (15)
              · by_cases h31 : (q + v + j) ≥ (29)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h32 : (v + j) ≤ (22)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h33 : (u + j) ≥ (28)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h34 : (q + u + j) ≥ (28)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h35 : (u + j) ≤ (22)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h36 : (v + u) ≥ (28)
                · by_cases h37 : (v + u + j) ≥ (29)
                  · refine ⟨0,2,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h38 : (u + j) ≥ (28)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h39 : (v + u) ≤ (21)
            · by_cases h40 : (j) ≤ (17)
              · by_cases h41 : (v + j) ≤ (22)
                · by_cases h42 : (u + j) ≤ (21)
                  · by_cases h43 : (q + v + u + j) ≥ (6)
                    · by_cases h44 : (u) ≤ (16)
                      · by_cases h45 : (v + u + j) ≤ (26)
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
                      · by_cases h49 : (q + v) ≤ (12)
                        · by_cases h50 : (q + v + j) ≤ (13)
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
                  · by_cases h51 : (q + u) ≤ (25)
                    · by_cases h52 : (v + j) ≥ (2)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h53 : (q + v + j) ≤ (13)
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h54 : (q + u) ≤ (12)
                · by_cases h55 : (v + u) ≤ (12)
                  · by_cases h56 : (q + v + u) ≤ (12)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h57 : (q + j) ≤ (26)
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
            · by_cases h58 : (q + v) ≤ (12)
              · by_cases h59 : (v + j) ≤ (13)
                · by_cases h60 : (q + v + j) ≤ (13)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h61 : (q + u) ≤ (25)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 26 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (32)
  · by_cases h1 : (q + u + j) ≥ (28)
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
theorem sbox_26_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 16)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (45)
  · by_cases h1 : (q + v + u) ≥ (26)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≤ (26)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u) ≤ (20)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (32)
    · by_cases h5 : (q + j) ≤ (26)
      · by_cases h6 : (q) ≤ (12)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h7 : (q + v + u) ≥ (27)
          · by_cases h8 : (q + v + j) ≥ (27)
            · by_cases h9 : (v + u + j) ≥ (17)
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
    · by_cases h10 : (v + j) ≤ (22)
      · by_cases h11 : (v + u + j) ≤ (26)
        · by_cases h12 : (v + u) ≤ (21)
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
theorem sbox_26_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 16)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (q + u + j) ≥ (28)
  · by_cases h1 : (q + v + u + j) ≥ (45)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≥ (22)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h3 : (q) ≤ (12)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_1_4 (q v u j : ℤ)
    (qb : 17 ≤ q ∧ q ≤ 17)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (v + u + j) ≥ (29)
  · by_cases h1 : (v + j) ≥ (12)
    · by_cases h2 : (v + u) ≥ (10)
      · by_cases h3 : (q + u + j) ≤ (64)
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
  · by_cases h4 : (v + j) ≤ (4)
    · by_cases h5 : (q + u) ≥ (31)
      · by_cases h6 : (v + u + j) ≤ (25)
        · refine ⟨2,-1,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h7 : (q + u + j) ≥ (28)
      · by_cases h8 : (v + u) ≤ (19)
        · by_cases h9 : (v + j) ≤ (22)
          · by_cases h10 : (v) ≤ (3)
            · refine ⟨1,-1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h11 : (v + j) ≥ (12)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h12 : (u + j) ≤ (21)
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
theorem sbox_26_1_5 (q v u j : ℤ)
    (qb : 17 ≤ q ∧ q ≤ 17)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 26 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_1_6 (q v u j : ℤ)
    (qb : 17 ≤ q ∧ q ≤ 17)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  by_cases h0 : (q + u + j) ≤ (37)
  · by_cases h1 : (v + j) ≥ (12)
    · by_cases h2 : (q + u) ≤ (19)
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
theorem sbox_26_1_7 (q v u j : ℤ)
    (qb : 17 ≤ q ∧ q ≤ 17)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_26_1 (q v u j : ℤ)
    (hc : CanonicalBlock 26 13 17 5 4 5 13 14 q v u j)
    : HasCarry 26 27 13 14 17 5 4 5 13 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_26_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_26_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_26_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_26_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_26_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_26_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_26_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_26_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (v + u + j) ≥ (41)
  · by_cases h1 : (q + v) ≤ (11)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (14)
      · by_cases h3 : (v + u) ≥ (26)
        · by_cases h4 : (q + j) ≤ (26)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (u + j) ≤ (47)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (v + j) ≥ (29)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (q + u + j) ≤ (38)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h8 : (v + j) ≥ (29)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h9 : (q + v + u + j) ≥ (32)
    · by_cases h10 : (q + u + j) ≤ (38)
      · by_cases h11 : (q + u) ≤ (24)
        · by_cases h12 : (q + j) ≤ (25)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h13 : (q + v + j) ≥ (29)
            · by_cases h14 : (q + u + j) ≥ (27)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h15 : (v + j) ≥ (29)
                · refine ⟨0,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h16 : (u + j) ≥ (28)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h17 : (q + u + j) ≥ (28)
          · by_cases h18 : (q + v + u) ≥ (26)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (v + u) ≥ (28)
            · by_cases h20 : (v + u + j) ≥ (29)
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h21 : (v + u + j) ≥ (15)
      · by_cases h22 : (q + u) ≤ (24)
        · by_cases h23 : (q + j) ≤ (25)
          · by_cases h24 : (v + j) ≥ (2)
            · by_cases h25 : (v + u) ≥ (1)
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
      · by_cases h26 : (q + v + u + j) ≥ (6)
        · by_cases h27 : (q + v + j) ≥ (2)
          · by_cases h28 : (q + v + u) ≥ (1)
            · by_cases h29 : (q + u + j) ≥ (1)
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
theorem sbox_26_0_1 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (u + j) ≥ (28)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (12)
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
    · by_cases h4 : (q + u) ≤ (11)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_2 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_3 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 20)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (v + u + j) ≥ (15)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 26 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (32)
  · by_cases h1 : (v + u + j) ≥ (29)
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
theorem sbox_26_0_5 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 26 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 26)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  by_cases h0 : (q + j) ≤ (25)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≤ (10)
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_26_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_26_0 (q v u j : ℤ)
    (hc : CanonicalBlock 26 13 17 5 4 5 13 14 q v u j)
    (ht : TailBelow q v u j 5 1 6 21)
    : HasCarry 26 27 13 14 17 5 4 5 14 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_26_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_26_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_26_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_26_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_26_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_26_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_26_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_26_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_26 : Radices 26 27 703 9504 165196 13 14 17 5 4 5 := by
  constructor <;> decide

private theorem numeric_digits_26_1 : Digits 27 703 9504 165196 5 1 6 21 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_26_1 : ValidFixed 26 1 27 13 14 17 5 4 5 14 5 1 6 21 := by decide

private theorem numeric_digits_26_2 : Digits 27 703 9504 165196 10 2 13 15 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_26_2 : ValidFixed 26 2 27 13 14 17 5 4 5 28 10 2 13 15 := by decide

theorem exact_small_26 : g 26 6 = 2361150 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 26 6 = [0,1,27,703,9504,165196] from A369818.fifth_2 2)
  have hA : Admissible 26 (positivePrefix 26 5) 2361150 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_26 numeric_digits_26_1 numeric_valid_26_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_26 numeric_digits_26_2 numeric_valid_26_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_26 numeric_digits_26_1
    (U₀ := 13) (J₀ := 14) (P := 14) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_26_1
  · intro q v u j hc' ht; exact Or.inl (scover_26_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_26

end A369819
