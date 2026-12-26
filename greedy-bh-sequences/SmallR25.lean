module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (48)
  · by_cases h1 : (q + u) ≥ (21)
    · by_cases h2 : (q + u + j) ≥ (44)
      · by_cases h3 : (q + v + u) ≥ (25)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (19)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (38)
        · by_cases h6 : (j) ≤ (21)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (21)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h8 : (v + u) ≥ (25)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h9 : (q + v) ≤ (12)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h10 : (v + u + j) ≥ (39)
        · by_cases h11 : (q) ≤ (12)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (v + u + j) ≤ (43)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h13 : (v + u) ≤ (21)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h14 : (v + u + j) ≥ (39)
    · by_cases h15 : (q + v) ≤ (12)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h16 : (q + v + u) ≥ (26)
        · by_cases h17 : (q + v + j) ≥ (18)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h18 : (v + j) ≥ (28)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h19 : (v + u) ≤ (21)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h20 : (q + v + u + j) ≥ (23)
      · by_cases h21 : (q + v + j) ≥ (19)
        · by_cases h22 : (v + u) ≤ (21)
          · by_cases h23 : (q + j) ≥ (14)
            · by_cases h24 : (u) ≤ (16)
              · by_cases h25 : (q + u + j) ≥ (18)
                · by_cases h26 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h27 : (u + j) ≤ (12)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h28 : (q + v) ≥ (9)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h29 : (q + u) ≤ (24)
              · by_cases h30 : (v + u + j) ≥ (14)
                · by_cases h31 : (q) ≤ (12)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h32 : (v + u + j) ≤ (18)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨2,0,0,-2,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h33 : (q + v) ≥ (9)
            · by_cases h34 : (q + v + u + j) ≥ (35)
              · by_cases h35 : (q + v + u) ≥ (26)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h36 : (q + u) ≤ (24)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h37 : (u + j) ≥ (27)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h38 : (q + u) ≤ (24)
          · by_cases h39 : (v + u + j) ≥ (14)
            · by_cases h40 : (q + u + j) ≤ (37)
              · by_cases h41 : (q) ≤ (12)
                · by_cases h42 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h43 : (v) ≤ (3)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h44 : (j) ≤ (9)
            · by_cases h45 : (v + j) ≤ (13)
              · by_cases h46 : (q + v + u) ≥ (26)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h47 : (v + u) ≤ (20)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h48 : (q + v) ≥ (9)
                · by_cases h49 : (q + v + j) ≥ (18)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,2,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h50 : (j) ≤ (8)
        · by_cases h51 : (u + j) ≤ (13)
          · by_cases h52 : (v + j) ≤ (13)
            · by_cases h53 : (v + u + j) ≤ (18)
              · by_cases h54 : (q + v + u) ≥ (2)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h55 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h56 : (u) ≤ (12)
          · by_cases h57 : (q + u) ≤ (12)
            · by_cases h58 : (v + u) ≤ (12)
              · by_cases h59 : (q + v + u) ≤ (12)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h60 : (v + u + j) ≥ (14)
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
theorem sbox_25_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 25 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (q + v + u) ≥ (26)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (q + u + j) ≥ (18)
  · by_cases h1 : (q + j) ≥ (14)
    · by_cases h2 : (v + u + j) ≤ (43)
      · by_cases h3 : (v + u) ≤ (21)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + v + u) ≥ (26)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (q) ≤ (12)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h6 : (q) ≤ (12)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,2,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h7 : (q) ≤ (12)
    · by_cases h8 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,1,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 12 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35)
  · by_cases h1 : (q + v + u) ≥ (26)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_4 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (v + u + j) ≤ (10)
  · by_cases h1 : (j) ≤ (8)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,-1,1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (35)
    · by_cases h3 : (u) ≤ (16)
      · by_cases h4 : (v + j) ≥ (3)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (v + j) ≤ (13)
        · by_cases h6 : (q + u + j) ≥ (37)
          · refine ⟨2,-1,1,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_5 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 25 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_6 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_1_7 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_25_1 (q v u j : ℤ)
    (hc : CanonicalBlock 25 13 16 5 4 22 12 13 q v u j)
    : HasCarry 25 26 13 (-13) 16 5 4 22 12 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_25_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_25_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_25_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_25_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_25_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_25_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_25_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_25_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  by_cases h0 : (v + u + j) ≥ (52)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (39)
    · by_cases h2 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (26)
        · by_cases h4 : (u + j) ≤ (37)
          · by_cases h5 : (j) ≤ (20)
            · by_cases h6 : (q + v + j) ≥ (18)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + j) ≤ (25)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (q + u) ≤ (22)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h9 : (v + j) ≥ (28)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h10 : (v + u + j) ≥ (14)
      · by_cases h11 : (q + u + j) ≤ (36)
        · by_cases h12 : (q + u) ≤ (23)
          · by_cases h13 : (q + j) ≤ (24)
            · by_cases h14 : (v + j) ≥ (2)
              · by_cases h15 : (v + u) ≥ (1)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h16 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h17 : (v + j) ≤ (12)
            · by_cases h18 : (j) ≤ (8)
              · by_cases h19 : (q + v + u) ≥ (26)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h20 : (q + v + j) ≤ (12)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h21 : (q + v) ≥ (9)
              · by_cases h22 : (q + v + j) ≥ (18)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h23 : (v + u) ≥ (27)
                  · by_cases h24 : (q + j) ≤ (10)
                    · refine ⟨0,2,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h25 : (j) ≤ (7)
        · by_cases h26 : (q + v + u) ≥ (2)
          · by_cases h27 : (v + j) ≤ (12)
            · by_cases h28 : (u + j) ≤ (12)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h29 : (q + j) ≤ (9)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_1 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  by_cases h0 : (u + j) ≥ (27)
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
    · by_cases h4 : (q + j) ≤ (24)
      · by_cases h5 : (v + u + j) ≥ (14)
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
theorem sbox_25_0_2 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  by_cases h0 : (u + j) ≥ (27)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (14)
    · by_cases h2 : (q + j) ≤ (24)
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
    · by_cases h4 : (j) ≤ (7)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_3 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 19 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 12)
    (ub : 25 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  by_cases h0 : (q + v + u) ≥ (26)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_5 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 25 ≤ u ∧ u ≤ 25)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 25)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  by_cases h0 : (q + j) ≤ (24)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (26)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_25_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 13 ≤ v ∧ v ≤ 13)
    (ub : 12 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_25_0 (q v u j : ℤ)
    (hc : CanonicalBlock 25 13 16 5 4 22 12 13 q v u j)
    (ht : TailBelow q v u j 5 1 19 7)
    : HasCarry 25 26 13 (-13) 16 5 4 22 13 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_25_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_25_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_25_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_25_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_25_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_25_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_25_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_25_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_25 : Radices 25 26 651 8788 143989 13 (-13) 16 5 4 22 := by
  constructor <;> decide

private theorem numeric_digits_25_1 : Digits 26 651 8788 143989 5 1 19 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_25_1 : ValidFixed 25 1 26 13 (-13) 16 5 4 22 13 5 1 19 7 := by decide

private theorem numeric_digits_25_2 : Digits 26 651 8788 143989 10 3 13 13 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_25_2 : ValidFixed 25 2 26 13 (-13) 16 5 4 22 26 10 3 13 13 := by decide

theorem exact_small_25 : g 25 6 = 1916949 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 25 6 = [0,1,26,651,8788,143989] from A369818.fifth_1 2)
  have hA : Admissible 25 (positivePrefix 25 5) 1916949 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_25 numeric_digits_25_1 numeric_valid_25_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_25 numeric_digits_25_2 numeric_valid_25_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_25 numeric_digits_25_1
    (U₀ := 12) (J₀ := 13) (P := 13) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_25_1
  · intro q v u j hc' ht; exact Or.inl (scover_25_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_25

end A369819
