module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_22_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (39)
  · by_cases h1 : (q + v) ≥ (7)
    · by_cases h2 : (v + j) ≥ (10)
      · by_cases h3 : (q + v + j) ≥ (24)
        · by_cases h4 : (v + u) ≥ (8)
          · by_cases h5 : (q + v + u) ≥ (22)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h6 : (v + u) ≤ (17)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h7 : (q + v) ≤ (11)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h8 : (q + u) ≥ (20)
          · by_cases h9 : (v + j) ≤ (19)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (v + u) ≥ (22)
              · refine ⟨0,1,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h11 : (q + v) ≤ (11)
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
  · by_cases h12 : (v + u + j) ≥ (35)
    · by_cases h13 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h14 : (q + u) ≤ (22)
        · by_cases h15 : (q + j) ≤ (23)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h16 : (q + v + u + j) ≥ (28)
      · by_cases h17 : (q + u) ≤ (22)
        · by_cases h18 : (q + j) ≤ (23)
          · by_cases h19 : (q + u + j) ≤ (34)
            · by_cases h20 : (q) ≤ (11)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h21 : (v + u + j) ≤ (23)
                · by_cases h22 : (v + u) ≤ (18)
                  · by_cases h23 : (v + j) ≤ (19)
                    · by_cases h24 : (u + j) ≤ (20)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,1,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h25 : (q + v) ≥ (18)
                  · by_cases h26 : (v) ≥ (5)
                    · refine ⟨1,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h27 : (q + v) ≤ (11)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h28 : (q + v + j) ≥ (25)
            · by_cases h29 : (q + u + j) ≥ (25)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h30 : (q + v) ≥ (8)
                · by_cases h31 : (u + j) ≤ (20)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h32 : (q + u) ≥ (9)
              · by_cases h33 : (v + j) ≤ (19)
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h34 : (q + u + j) ≥ (26)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h35 : (q + v) ≥ (7)
            · by_cases h36 : (u + j) ≤ (21)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h37 : (u + j) ≥ (24)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h38 : (v + u) ≤ (18)
          · by_cases h39 : (v + j) ≤ (19)
            · by_cases h40 : (q + v + u + j) ≥ (6)
              · by_cases h41 : (v + u + j) ≤ (23)
                · by_cases h42 : (u) ≤ (15)
                  · by_cases h43 : (j) ≤ (16)
                    · by_cases h44 : (u + j) ≤ (20)
                      · by_cases h45 : (q + u + j) ≥ (3)
                        · by_cases h46 : (q + v + j) ≥ (2)
                          · by_cases h47 : (q + v + u) ≥ (1)
                            · refine ⟨1,0,0,0,?_⟩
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
                      · refine ⟨0,1,0,0,?_⟩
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
            · by_cases h48 : (q + j) ≤ (23)
              · by_cases h49 : (v + u) ≥ (1)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h50 : (q + v) ≤ (11)
            · by_cases h51 : (v + j) ≤ (12)
              · by_cases h52 : (q + v + j) ≤ (12)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h53 : (q + u) ≤ (22)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 22 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (28)
  · by_cases h1 : (q + u + j) ≥ (26)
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
theorem sbox_22_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (39)
  · by_cases h1 : (q + v + u) ≥ (22)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (23)
    · by_cases h3 : (v + j) ≤ (19)
      · by_cases h4 : (v + u) ≤ (18)
        · by_cases h5 : (q + u + j) ≥ (3)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h6 : (q + v + u) ≥ (23)
          · refine ⟨1,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q + v + j) ≥ (24)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q + v) ≤ (11)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + j) ≤ (23)
        · by_cases h10 : (q) ≤ (11)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h11 : (q + u + j) ≥ (25)
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (u + j) ≤ (20)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (q + u + j) ≥ (26)
  · by_cases h1 : (v + u + j) ≥ (25)
    · by_cases h2 : (q + v + u + j) ≥ (39)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u) ≥ (20)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h4 : (q) ≤ (11)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_1_4 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (v + u + j) ≥ (25)
  · by_cases h1 : (v + j) ≥ (10)
    · by_cases h2 : (v + u) ≥ (8)
      · by_cases h3 : (q + u + j) ≤ (57)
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
  · by_cases h4 : (q + u + j) ≥ (26)
    · by_cases h5 : (v + u) ≤ (16)
      · by_cases h6 : (v + j) ≤ (19)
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
theorem sbox_22_1_5 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 22 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_1_6 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  by_cases h0 : (v + j) ≥ (10)
  · by_cases h1 : (q + u + j) ≤ (34)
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
theorem sbox_22_1_7 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_22_1 (q v u j : ℤ)
    (hc : CanonicalBlock 22 11 15 3 4 5 11 12 q v u j)
    : HasCarry 22 23 11 12 15 3 4 5 10 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_22_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_22_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_22_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_22_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_22_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_22_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_22_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_22_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_22_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  by_cases h0 : (v + u + j) ≥ (35)
  · by_cases h1 : (q + v) ≤ (10)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + j) ≥ (25)
      · by_cases h3 : (q + u) ≤ (20)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u + j) ≥ (47)
          · refine ⟨0,2,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (v + u) ≥ (22)
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h6 : (u + j) ≥ (24)
    · by_cases h7 : (q + v) ≤ (10)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h8 : (q + u) ≤ (21)
        · by_cases h9 : (q + j) ≤ (22)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,2,0,-1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h10 : (v + u + j) ≥ (13)
      · by_cases h11 : (q + u) ≤ (21)
        · by_cases h12 : (q + j) ≤ (22)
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
          · by_cases h15 : (q + v + u + j) ≥ (28)
            · by_cases h16 : (v + j) ≥ (25)
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h17 : (q + v + u + j) ≥ (28)
          · by_cases h18 : (v + u) ≥ (24)
            · refine ⟨0,2,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h19 : (q + v + u + j) ≥ (6)
        · by_cases h20 : (q + u + j) ≥ (3)
          · by_cases h21 : (q + v + j) ≥ (2)
            · by_cases h22 : (q + v + u) ≥ (1)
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
theorem sbox_22_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  by_cases h0 : (u + j) ≥ (24)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (11)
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
    · by_cases h4 : (q + v + u) ≤ (10)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (21)
        · by_cases h6 : (q + j) ≤ (22)
          · by_cases h7 : (v + u + j) ≥ (13)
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
theorem sbox_22_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  by_cases h0 : (u + j) ≥ (24)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (13)
    · by_cases h2 : (q + j) ≤ (22)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≤ (10)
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
theorem sbox_22_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 22 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  by_cases h0 : (q + j) ≤ (0)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v) ≤ (10)
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 22 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  by_cases h0 : (q + j) ≤ (22)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (24)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_22_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_22_0 (q v u j : ℤ)
    (hc : CanonicalBlock 22 11 15 3 4 5 11 12 q v u j)
    (ht : TailBelow q v u j 4 5 18 3)
    : HasCarry 22 23 11 12 15 3 4 5 11 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_22_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_22_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_22_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_22_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_22_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_22_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_22_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_22_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_22 : Radices 22 23 507 5842 89248 11 12 15 3 4 5 := by
  constructor <;> decide

private theorem numeric_digits_22_1 : Digits 23 507 5842 89248 4 5 18 3 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_22_1 : ValidFixed 22 1 23 11 12 15 3 4 5 11 4 5 18 3 := by decide

private theorem numeric_digits_22_2 : Digits 23 507 5842 89248 9 0 2 16 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_22_2 : ValidFixed 22 2 23 11 12 15 3 4 5 22 9 0 2 16 := by decide

theorem exact_small_22 : g 22 6 = 1008048 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 22 6 = [0,1,23,507,5842,89248] from A369818.fifth_4 1)
  have hA : Admissible 22 (positivePrefix 22 5) 1008048 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_22 numeric_digits_22_1 numeric_valid_22_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_22 numeric_digits_22_2 numeric_valid_22_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_22 numeric_digits_22_1
    (U₀ := 11) (J₀ := 12) (P := 11) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_22_1
  · intro q v u j hc' ht; exact Or.inl (scover_22_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_22

end A369819
