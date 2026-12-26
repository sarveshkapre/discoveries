module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_19_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (37)
  · by_cases h1 : (q + u) ≥ (16)
    · by_cases h2 : (q + u + j) ≥ (34)
      · by_cases h3 : (q + v + u) ≥ (19)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (14)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (29)
        · by_cases h6 : (j) ≤ (16)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (16)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h8 : (v + u) ≥ (19)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h9 : (q + v) ≤ (9)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h10 : (v + u + j) ≥ (30)
        · by_cases h11 : (q) ≤ (9)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h12 : (v + u + j) ≥ (30)
    · by_cases h13 : (q + v) ≤ (9)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h14 : (q + v + u) ≥ (20)
        · by_cases h15 : (q + v + j) ≥ (14)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h16 : (v + j) ≥ (22)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h17 : (v + u) ≤ (16)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h18 : (q + v + u + j) ≥ (18)
      · by_cases h19 : (q + v + j) ≥ (15)
        · by_cases h20 : (v + u) ≤ (16)
          · by_cases h21 : (q + j) ≥ (11)
            · by_cases h22 : (u) ≤ (12)
              · by_cases h23 : (q + u + j) ≥ (14)
                · by_cases h24 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h25 : (u + j) ≤ (9)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h26 : (q + v) ≥ (7)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h27 : (q + u) ≤ (18)
              · by_cases h28 : (v + u + j) ≥ (11)
                · by_cases h29 : (q) ≤ (9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h30 : (v + u + j) ≤ (14)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h31 : (q + v) ≥ (7)
            · by_cases h32 : (q + v + u + j) ≥ (27)
              · by_cases h33 : (q + v + u) ≥ (20)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h34 : (q + u) ≤ (18)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h35 : (u + j) ≥ (21)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h36 : (q + u) ≤ (18)
          · by_cases h37 : (q + u + j) ≤ (28)
            · by_cases h38 : (v + u + j) ≥ (11)
              · by_cases h39 : (q) ≤ (9)
                · by_cases h40 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h41 : (v) ≤ (2)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h42 : (j) ≤ (7)
            · by_cases h43 : (v + j) ≤ (10)
              · by_cases h44 : (q + v + u) ≥ (20)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h45 : (v + u) ≤ (15)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h46 : (q + v) ≥ (7)
                · by_cases h47 : (q + v + j) ≥ (14)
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
      · by_cases h48 : (j) ≤ (6)
        · by_cases h49 : (u + j) ≤ (10)
          · by_cases h50 : (v + j) ≤ (10)
            · by_cases h51 : (v + u + j) ≤ (14)
              · by_cases h52 : (q + v + u) ≥ (2)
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
          · by_cases h53 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h54 : (u) ≤ (9)
          · by_cases h55 : (q + u) ≤ (9)
            · by_cases h56 : (v + u) ≤ (9)
              · by_cases h57 : (q + v + u) ≤ (9)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h58 : (v + u + j) ≥ (11)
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
theorem sbox_19_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 19 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (q + v + u) ≥ (20)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (q + u + j) ≤ (7)
  · refine ⟨0,2,-1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≥ (11)
    · by_cases h2 : (v + u + j) ≤ (33)
      · by_cases h3 : (q + u + j) ≥ (14)
        · by_cases h4 : (v + u) ≤ (16)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + v + u) ≥ (20)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (u + j) ≤ (9)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q) ≤ (9)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q) ≤ (9)
      · by_cases h9 : (u + j) ≥ (1)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,0,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h10 : (u) ≤ (3)
        · refine ⟨1,0,0,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 11)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (27)
  · by_cases h1 : (q + v + u) ≥ (20)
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
theorem sbox_19_1_4 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (v + u + j) ≤ (8)
  · by_cases h1 : (j) ≤ (6)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,-1,1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (27)
    · by_cases h3 : (u) ≤ (12)
      · by_cases h4 : (v + j) ≥ (3)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (j) ≤ (7)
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
theorem sbox_19_1_5 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 19 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_1_6 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_1_7 (q v u j : ℤ)
    (qb : 12 ≤ q ∧ q ≤ 12)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 16)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_19_1 (q v u j : ℤ)
    (hc : CanonicalBlock 19 10 12 4 3 17 9 10 q v u j)
    : HasCarry 19 20 10 (-10) 12 4 3 17 9 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_19_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_19_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_19_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_19_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_19_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_19_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_19_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_19_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  by_cases h0 : (v + u + j) ≥ (40)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (30)
    · by_cases h2 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (20)
        · by_cases h4 : (j) ≤ (15)
          · by_cases h5 : (u) ≥ (10)
            · by_cases h6 : (v + u) ≥ (19)
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≤ (16)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h8 : (v + j) ≥ (22)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h9 : (v + u + j) ≥ (11)
      · by_cases h10 : (q + u + j) ≤ (27)
        · by_cases h11 : (q + u) ≤ (17)
          · by_cases h12 : (q + j) ≤ (18)
            · by_cases h13 : (v + j) ≥ (2)
              · by_cases h14 : (v + u) ≥ (1)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h15 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h16 : (v + j) ≤ (9)
            · by_cases h17 : (j) ≤ (6)
              · by_cases h18 : (q + v + u) ≥ (20)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h19 : (q + v) ≥ (7)
              · by_cases h20 : (q + j) ≤ (7)
                · refine ⟨0,2,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h21 : (q + v) ≤ (8)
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
      · by_cases h22 : (j) ≤ (5)
        · by_cases h23 : (q + v + u) ≥ (2)
          · by_cases h24 : (v + j) ≤ (9)
            · by_cases h25 : (u + j) ≤ (9)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h26 : (q + j) ≤ (6)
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
theorem sbox_19_0_1 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  by_cases h0 : (u + j) ≥ (21)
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
      · by_cases h5 : (q + u) ≤ (17)
        · by_cases h6 : (q + j) ≤ (18)
          · by_cases h7 : (v + u + j) ≥ (11)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_2 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  by_cases h0 : (u + j) ≥ (21)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (11)
    · by_cases h2 : (q + j) ≤ (18)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (9)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_3 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 15 ≤ u ∧ u ≤ 15)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 9)
    (ub : 19 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  by_cases h0 : (q + v + u) ≥ (20)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 19 ≤ u ∧ u ≤ 19)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  by_cases h0 : (q + j) ≤ (18)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (20)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_19_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 10 ≤ v ∧ v ≤ 10)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_19_0 (q v u j : ℤ)
    (hc : CanonicalBlock 19 10 12 4 3 17 9 10 q v u j)
    (ht : TailBelow q v u j 3 5 15 5)
    : HasCarry 19 20 10 (-10) 12 4 3 17 10 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_19_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_19_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_19_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_19_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_19_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_19_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_19_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_19_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_19 : Radices 19 20 381 4000 49601 10 (-10) 12 4 3 17 := by
  constructor <;> decide

private theorem numeric_digits_19_1 : Digits 20 381 4000 49601 3 5 15 5 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_19_1 : ValidFixed 19 1 20 10 (-10) 12 4 3 17 10 3 5 15 5 := by decide

private theorem numeric_digits_19_2 : Digits 20 381 4000 49601 7 1 1 19 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_19_2 : ValidFixed 19 2 20 10 (-10) 12 4 3 17 20 7 1 1 19 := by decide

theorem exact_small_19 : g 19 6 = 510220 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 19 6 = [0,1,20,381,4000,49601] from A369818.fifth_1 1)
  have hA : Admissible 19 (positivePrefix 19 5) 510220 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_19 numeric_digits_19_1 numeric_valid_19_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_19 numeric_digits_19_2 numeric_valid_19_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_19 numeric_digits_19_1
    (U₀ := 9) (J₀ := 10) (P := 10) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_19_1
  · intro q v u j hc' ht; exact Or.inl (scover_19_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_19

end A369819
