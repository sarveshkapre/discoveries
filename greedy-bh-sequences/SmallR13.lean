module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (v + u + j) ≥ (21)
  · by_cases h1 : (q + v) ≤ (6)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≤ (11)
      · by_cases h3 : (v + j) ≥ (16)
        · by_cases h4 : (q) ≤ (6)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (q + j) ≤ (13)
          · by_cases h6 : (q + u + j) ≤ (19)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h7 : (v + u) ≥ (13)
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h8 : (j) ≤ (11)
            · by_cases h9 : (v + u) ≤ (11)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h10 : (q + j) ≤ (14)
        · by_cases h11 : (v + u) ≥ (13)
          · by_cases h12 : (q) ≤ (6)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h13 : (j) ≤ (11)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
        · by_cases h14 : (q + u + j) ≥ (24)
          · by_cases h15 : (q + v + u + j) ≥ (26)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h16 : (u + j) ≥ (15)
    · by_cases h17 : (q + v) ≤ (6)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h18 : (v + u) ≥ (7)
        · by_cases h19 : (q + v + u) ≥ (14)
          · by_cases h20 : (j) ≤ (11)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h21 : (q + v + u + j) ≥ (13)
      · by_cases h22 : (q + v + j) ≤ (7)
        · by_cases h23 : (q + v) ≤ (6)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h24 : (q + u) ≥ (12)
            · by_cases h25 : (q + v + u) ≥ (14)
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h26 : (v + u) ≤ (11)
          · by_cases h27 : (q + j) ≥ (8)
            · by_cases h28 : (u) ≤ (8)
              · by_cases h29 : (q + v + j) ≥ (11)
                · by_cases h30 : (q + u + j) ≥ (10)
                  · by_cases h31 : (q + v + u) ≥ (1)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h32 : (v + u + j) ≥ (8)
                    · by_cases h33 : (q) ≤ (6)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h34 : (q + u) ≤ (12)
                  · by_cases h35 : (v + u + j) ≥ (8)
                    · by_cases h36 : (q) ≤ (6)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h37 : (v) ≤ (1)
                        · refine ⟨1,-1,1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨1,0,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h38 : (v) ≤ (1)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,0,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
              · by_cases h39 : (q + v + u) ≥ (14)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h40 : (q + u) ≤ (12)
              · by_cases h41 : (v + u + j) ≥ (8)
                · by_cases h42 : (q) ≤ (6)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h43 : (v + u + j) ≤ (10)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,0,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h44 : (q + v) ≥ (5)
            · by_cases h45 : (q + v + u + j) ≥ (19)
              · by_cases h46 : (q + v + u) ≥ (14)
                · by_cases h47 : (v + j) ≥ (3)
                  · by_cases h48 : (q + v + j) ≥ (10)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h49 : (q + u) ≥ (12)
                      · by_cases h50 : (v + j) ≤ (7)
                        · refine ⟨1,0,1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,2,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,0,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h51 : (q + u) ≤ (12)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h52 : (j) ≤ (4)
        · by_cases h53 : (u + j) ≤ (7)
          · by_cases h54 : (v + j) ≤ (7)
            · by_cases h55 : (q + v + u) ≥ (2)
              · by_cases h56 : (v + u + j) ≤ (10)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h57 : (v + j) ≤ (7)
            · by_cases h58 : (q + v + j) ≤ (7)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h59 : (u) ≤ (6)
          · by_cases h60 : (q + u) ≤ (6)
            · by_cases h61 : (v + u) ≤ (6)
              · by_cases h62 : (q + v + u) ≤ (6)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h63 : (v + u + j) ≥ (8)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (q + v + u) ≥ (14)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 7)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (q + j) ≤ (13)
  · by_cases h1 : (q) ≤ (6)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (q + u + j) ≥ (10)
      · by_cases h4 : (v + u) ≤ (11)
        · by_cases h5 : (q + j) ≥ (8)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h6 : (v + u + j) ≤ (23)
    · by_cases h7 : (v + u) ≤ (11)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h8 : (q + v) ≥ (12)
      · refine ⟨1,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 7)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (q) ≤ (6)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_4 (q v u j : ℤ)
    (qb : 8 ≤ q ∧ q ≤ 8)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (v + u + j) ≤ (6)
  · by_cases h1 : (j) ≤ (4)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,-1,1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≥ (17)
    · by_cases h3 : (v + j) ≤ (7)
      · by_cases h4 : (j) ≤ (5)
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (u + j) ≥ (16)
        · by_cases h6 : (v + u + j) ≥ (18)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h7 : (v + j) ≥ (3)
      · by_cases h8 : (u + j) ≤ (20)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h9 : (v) ≤ (1)
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_5 (q v u j : ℤ)
    (qb : 8 ≤ q ∧ q ≤ 8)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_6 (q v u j : ℤ)
    (qb : 8 ≤ q ∧ q ≤ 8)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_1_7 (q v u j : ℤ)
    (qb : 8 ≤ q ∧ q ≤ 8)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_13_1 (q v u j : ℤ)
    (hc : CanonicalBlock 13 7 8 3 2 12 6 7 q v u j)
    : HasCarry 13 14 7 (-7) 8 3 2 12 6 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_13_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_13_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_13_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_13_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_13_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_13_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_13_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_13_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  by_cases h0 : (v + u + j) ≥ (28)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (21)
    · by_cases h2 : (q + v) ≤ (5)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (14)
        · by_cases h4 : (q + j) ≤ (13)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (v + j) ≥ (16)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h6 : (u + j) ≤ (6)
      · by_cases h7 : (v + j) ≤ (6)
        · by_cases h8 : (j) ≤ (3)
          · by_cases h9 : (v + u + j) ≤ (9)
            · by_cases h10 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h11 : (v + u + j) ≥ (8)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q + v + u) ≤ (5)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h13 : (q + u + j) ≤ (18)
        · by_cases h14 : (q + u) ≤ (11)
          · by_cases h15 : (q + j) ≤ (12)
            · by_cases h16 : (v + j) ≥ (2)
              · by_cases h17 : (v + u) ≥ (1)
                · by_cases h18 : (v + u + j) ≥ (8)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h19 : (q + v + j) ≤ (6)
                    · refine ⟨0,0,1,0,?_⟩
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
            · by_cases h20 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h21 : (v + j) ≤ (6)
            · by_cases h22 : (q + v + u) ≥ (14)
              · by_cases h23 : (j) ≤ (4)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h24 : (q + v + j) ≤ (6)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h25 : (q + v) ≥ (5)
              · by_cases h26 : (q + j) ≤ (4)
                · refine ⟨0,2,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (q + v) ≤ (5)
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  by_cases h0 : (u + j) ≥ (15)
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
    · by_cases h4 : (q + j) ≤ (12)
      · by_cases h5 : (v + u + j) ≥ (8)
        · by_cases h6 : (v + u) ≥ (1)
          · refine ⟨0,1,0,1,?_⟩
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
theorem sbox_13_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  by_cases h0 : (u + j) ≥ (15)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (8)
    · by_cases h2 : (q + j) ≤ (12)
      · by_cases h3 : (v + j) ≥ (2)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (j) ≤ (3)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  by_cases h0 : (q + v + u) ≥ (14)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  by_cases h0 : (q + j) ≤ (12)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (14)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_13_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_13_0 (q v u j : ℤ)
    (hc : CanonicalBlock 13 7 8 3 2 12 6 7 q v u j)
    (ht : TailBelow q v u j 2 1 10 4)
    : HasCarry 13 14 7 (-7) 8 3 2 12 7 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_13_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_13_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_13_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_13_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_13_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_13_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_13_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_13_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_13 : Radices 13 14 183 1372 11565 7 (-7) 8 3 2 12 := by
  constructor <;> decide

private theorem numeric_digits_13_1 : Digits 14 183 1372 11565 2 1 10 4 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_13_1 : ValidFixed 13 1 14 7 (-7) 8 3 2 12 7 2 1 10 4 := by decide

private theorem numeric_digits_13_2 : Digits 14 183 1372 11565 4 3 7 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_13_2 : ValidFixed 13 2 14 7 (-7) 8 3 2 12 14 4 3 7 7 := by decide

theorem exact_small_13 : g 13 6 = 84026 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 13 6 = [0,1,14,183,1372,11565] from A369818.fifth_1 0)
  have hA : Admissible 13 (positivePrefix 13 5) 84026 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_13 numeric_digits_13_1 numeric_valid_13_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_13 numeric_digits_13_2 numeric_valid_13_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_13 numeric_digits_13_1
    (U₀ := 6) (J₀ := 7) (P := 7) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_13_1
  · intro q v u j hc' ht; exact Or.inl (scover_13_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_13

end A369819
