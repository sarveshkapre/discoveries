module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_18_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (32)
  · by_cases h1 : (q + v) ≥ (6)
    · by_cases h2 : (v + j) ≥ (9)
      · by_cases h3 : (q + v + j) ≥ (20)
        · by_cases h4 : (v + u) ≥ (7)
          · by_cases h5 : (q + v + u) ≥ (18)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h6 : (v + u) ≤ (14)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h7 : (q + v) ≤ (9)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h8 : (q + u) ≥ (16)
          · by_cases h9 : (v + j) ≤ (16)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,0,?_⟩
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
  · by_cases h10 : (v + u + j) ≥ (29)
    · by_cases h11 : (q + v) ≤ (9)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h12 : (q + u) ≤ (18)
        · by_cases h13 : (q + j) ≤ (19)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h14 : (q + v + u + j) ≥ (23)
      · by_cases h15 : (q + u) ≤ (18)
        · by_cases h16 : (q + j) ≤ (19)
          · by_cases h17 : (q + u + j) ≤ (28)
            · by_cases h18 : (q) ≤ (9)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h19 : (v + u + j) ≤ (19)
                · by_cases h20 : (v + u) ≤ (15)
                  · by_cases h21 : (v + j) ≤ (16)
                    · by_cases h22 : (u + j) ≤ (16)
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
                · by_cases h23 : (q + j) ≥ (15)
                  · refine ⟨2,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h24 : (q + v) ≤ (9)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,-1,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h25 : (q + v + j) ≥ (21)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h26 : (q + u) ≥ (7)
              · by_cases h27 : (v + j) ≤ (16)
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h28 : (q + u + j) ≥ (21)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h29 : (q + v) ≥ (6)
            · by_cases h30 : (u + j) ≤ (17)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h31 : (u + j) ≥ (20)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h32 : (v + u) ≤ (15)
          · by_cases h33 : (v + j) ≤ (16)
            · by_cases h34 : (q + v + u + j) ≥ (5)
              · by_cases h35 : (u) ≤ (12)
                · by_cases h36 : (j) ≤ (13)
                  · by_cases h37 : (u + j) ≤ (16)
                    · by_cases h38 : (v + u + j) ≤ (19)
                      · by_cases h39 : (q + v + j) ≥ (2)
                        · by_cases h40 : (q + u + j) ≥ (2)
                          · by_cases h41 : (q + v + u) ≥ (1)
                            · refine ⟨1,0,0,0,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨0,0,0,1,?_⟩
                              unfold CarryBudget mass
                              omega
                          · refine ⟨0,0,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,1,0,0,?_⟩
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
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h42 : (q + j) ≤ (19)
              · by_cases h43 : (v + u) ≥ (1)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h44 : (q + v) ≤ (9)
            · by_cases h45 : (v + j) ≤ (10)
              · by_cases h46 : (q + v + j) ≤ (10)
                · refine ⟨0,0,1,0,?_⟩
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
theorem sbox_18_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (23)
  · by_cases h1 : (q + u + j) ≥ (21)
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
theorem sbox_18_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (32)
  · by_cases h1 : (q + v + u) ≥ (18)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (19)
    · by_cases h3 : (v + j) ≤ (16)
      · by_cases h4 : (v + u) ≤ (15)
        · by_cases h5 : (q + u + j) ≥ (2)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h6 : (q + v + u) ≥ (19)
          · refine ⟨1,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q + v + j) ≥ (20)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q + v) ≤ (9)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + j) ≤ (19)
        · by_cases h10 : (q) ≤ (9)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (q + u + j) ≥ (21)
  · by_cases h1 : (v + u + j) ≥ (21)
    · by_cases h2 : (q + v + u + j) ≥ (32)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u) ≥ (16)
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
theorem sbox_18_1_4 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (v + u + j) ≥ (21)
  · by_cases h1 : (v + j) ≥ (9)
    · by_cases h2 : (v + u) ≥ (7)
      · by_cases h3 : (q + u + j) ≤ (46)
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
  · by_cases h4 : (q + u + j) ≥ (21)
    · by_cases h5 : (v + u) ≤ (13)
      · by_cases h6 : (v + j) ≤ (16)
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
theorem sbox_18_1_5 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_1_6 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  by_cases h0 : (v + j) ≥ (9)
  · by_cases h1 : (q + u + j) ≤ (27)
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
theorem sbox_18_1_7 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_18_1 (q v u j : ℤ)
    (hc : CanonicalBlock 18 9 12 3 3 4 9 10 q v u j)
    : HasCarry 18 19 9 10 12 3 3 4 8 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_18_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_18_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_18_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_18_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_18_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_18_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_18_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_18_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (v + u + j) ≥ (29)
  · by_cases h1 : (q + v) ≤ (8)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + j) ≥ (21)
      · by_cases h3 : (q + u) ≤ (16)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u + j) ≥ (39)
          · refine ⟨0,2,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (v + u) ≥ (18)
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h6 : (q + u + j) ≤ (27)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h7 : (u + j) ≥ (20)
    · by_cases h8 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + u) ≤ (17)
        · by_cases h10 : (q + j) ≤ (18)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h11 : (v + u + j) ≥ (11)
      · by_cases h12 : (q + u) ≤ (17)
        · by_cases h13 : (q + j) ≤ (18)
          · by_cases h14 : (v + j) ≥ (2)
            · by_cases h15 : (v + u) ≥ (1)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (q + v + u + j) ≥ (23)
            · by_cases h17 : (q + v + j) ≥ (21)
              · by_cases h18 : (q + u + j) ≥ (20)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h19 : (q + v + u) ≤ (8)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h20 : (q + v + u + j) ≥ (23)
          · by_cases h21 : (q + u + j) ≥ (21)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h22 : (v + u) ≥ (20)
              · by_cases h23 : (v + u + j) ≥ (21)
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
      · by_cases h24 : (q + v + u + j) ≥ (5)
        · by_cases h25 : (q + v + j) ≥ (2)
          · by_cases h26 : (q + u + j) ≥ (2)
            · by_cases h27 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (u + j) ≥ (20)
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
    · by_cases h4 : (v + u + j) ≥ (11)
      · by_cases h5 : (q + j) ≤ (18)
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
theorem sbox_18_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (v + u + j) ≥ (11)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (q + j) ≤ (0)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + u + j) ≥ (23)
    · by_cases h2 : (v + u + j) ≥ (21)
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
theorem sbox_18_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 18)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  by_cases h0 : (q + j) ≤ (18)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (20)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_18_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_18_0 (q v u j : ℤ)
    (hc : CanonicalBlock 18 9 12 3 3 4 9 10 q v u j)
    (ht : TailBelow q v u j 4 1 4 15)
    : HasCarry 18 19 9 10 12 3 3 4 9 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_18_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_18_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_18_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_18_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_18_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_18_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_18_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_18_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_18 : Radices 18 19 343 3268 40306 9 10 12 3 3 4 := by
  constructor <;> decide

private theorem numeric_digits_18_1 : Digits 19 343 3268 40306 4 1 4 15 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_18_1 : ValidFixed 18 1 19 9 10 12 3 3 4 9 4 1 4 15 := by decide

private theorem numeric_digits_18_2 : Digits 19 343 3268 40306 8 2 9 11 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_18_2 : ValidFixed 18 2 19 9 10 12 3 3 4 18 8 2 9 11 := by decide

theorem exact_small_18 : g 18 6 = 376260 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 18 6 = [0,1,19,343,3268,40306] from A369818.fifth_0 1)
  have hA : Admissible 18 (positivePrefix 18 5) 376260 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_18 numeric_digits_18_1 numeric_valid_18_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_18 numeric_digits_18_2 numeric_valid_18_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_18 numeric_digits_18_1
    (U₀ := 9) (J₀ := 10) (P := 9) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_18_1
  · intro q v u j hc' ht; exact Or.inl (scover_18_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_18

end A369819
