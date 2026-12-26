module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 13)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40)
  · by_cases h1 : (q + u) ≥ (19)
    · by_cases h2 : (q + u + j) ≥ (38)
      · by_cases h3 : (q + v + u) ≥ (21)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + j) ≥ (25)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (q + v) ≥ (7)
        · by_cases h6 : (u + j) ≤ (33)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≥ (21)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (v + u + j) ≤ (36)
        · by_cases h10 : (v + u) ≤ (18)
          · by_cases h11 : (u + j) ≤ (33)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h12 : (v + j) ≥ (24)
          · by_cases h13 : (q) ≤ (11)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h14 : (v + u + j) ≥ (33)
    · by_cases h15 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h16 : (q + v + u) ≥ (22)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h17 : (q + v + u + j) ≥ (19)
      · by_cases h18 : (q + v + j) ≥ (15)
        · by_cases h19 : (v + u) ≤ (18)
          · by_cases h20 : (q + j) ≥ (12)
            · by_cases h21 : (q + u + j) ≥ (16)
              · by_cases h22 : (u) ≤ (15)
                · by_cases h23 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h24 : (q + v) ≥ (7)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h25 : (q + v) ≥ (8)
                · by_cases h26 : (u + j) ≤ (11)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h27 : (q + u) ≤ (21)
              · by_cases h28 : (v + u + j) ≥ (12)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h29 : (v + j) ≤ (10)
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h30 : (q + v) ≥ (7)
            · by_cases h31 : (q + v + u + j) ≥ (29)
              · by_cases h32 : (q + v + u) ≥ (22)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h33 : (q + u) ≤ (21)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h34 : (u + j) ≥ (23)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h35 : (q + u) ≤ (21)
          · by_cases h36 : (v + u + j) ≥ (12)
            · by_cases h37 : (q) ≤ (11)
              · by_cases h38 : (v + j) ≥ (2)
                · by_cases h39 : (q + u + j) ≤ (32)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h40 : (j) ≤ (8)
            · by_cases h41 : (v + j) ≤ (10)
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h42 : (v + u) ≥ (23)
                · by_cases h43 : (q + j) ≤ (10)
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
      · by_cases h44 : (j) ≤ (7)
        · by_cases h45 : (v + j) ≤ (10)
          · by_cases h46 : (u + j) ≤ (12)
            · by_cases h47 : (v + u + j) ≤ (15)
              · by_cases h48 : (q + v + u) ≥ (2)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h49 : (v + u + j) ≥ (12)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h50 : (q + j) ≤ (9)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h51 : (q + v) ≥ (8)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 13)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 21 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (q + v + u) ≥ (22)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 13)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (q + u + j) ≤ (9)
  · refine ⟨0,2,-1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≥ (12)
    · by_cases h2 : (v + u + j) ≤ (36)
      · by_cases h3 : (q + u + j) ≥ (16)
        · by_cases h4 : (v + u) ≤ (18)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + v + u) ≥ (22)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (u + j) ≤ (11)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q + v) ≤ (11)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h8 : (q) ≤ (11)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h9 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 13)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (29)
  · by_cases h1 : (q + v + u) ≥ (22)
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
theorem sbox_21_1_4 (q v u j : ℤ)
    (qb : 14 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (v + u + j) ≤ (7)
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + u) ≥ (29)
    · by_cases h2 : (v + j) ≤ (8)
      · refine ⟨1,0,1,-1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (u + j) ≥ (24)
        · by_cases h4 : (v + u + j) ≥ (26)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h5 : (u + j) ≤ (33)
      · by_cases h6 : (v + j) ≥ (1)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,-1,1,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_5 (q v u j : ℤ)
    (qb : 14 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 21 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_6 (q v u j : ℤ)
    (qb : 14 ≤ q ∧ q ≤ 14)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_1_7 (q v u j : ℤ)
    (qb : 14 ≤ q ∧ q ≤ 14)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_21_1 (q v u j : ℤ)
    (hc : CanonicalBlock 21 11 14 3 4 18 10 11 q v u j)
    : HasCarry 21 22 11 (-11) 14 3 4 18 9 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_21_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_21_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_21_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_21_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_21_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_21_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_21_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_21_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_21_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 0 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (v + u + j) ≥ (33)
  · by_cases h1 : (q + v) ≤ (10)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + j) ≥ (24)
      · by_cases h3 : (q + u) ≤ (19)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + u + j) ≥ (38)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (v + u) ≥ (21)
        · refine ⟨0,1,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h6 : (q + v + u) ≥ (22)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (17)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
  · by_cases h8 : (u + j) ≥ (23)
    · by_cases h9 : (q + v) ≤ (10)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h10 : (q + u) ≤ (20)
        · by_cases h11 : (q + j) ≤ (21)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h12 : (v + u + j) ≥ (12)
      · by_cases h13 : (q + u) ≤ (20)
        · by_cases h14 : (q + j) ≤ (21)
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
        · by_cases h17 : (v + j) ≤ (9)
          · by_cases h18 : (q + v + u) ≥ (22)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (q + v + j) ≥ (14)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h20 : (j) ≤ (6)
        · by_cases h21 : (q + v + u) ≥ (2)
          · by_cases h22 : (v + j) ≤ (9)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h23 : (q + u + j) ≤ (8)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h24 : (q + v + u) ≤ (10)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h25 : (q + v + j) ≥ (14)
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
theorem sbox_21_0_1 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 20)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (u + j) ≥ (23)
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
      · by_cases h5 : (q + u) ≤ (20)
        · by_cases h6 : (q + j) ≤ (21)
          · by_cases h7 : (v + u + j) ≥ (12)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≤ (9)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + j) ≤ (9)
          · by_cases h10 : (q + v + u) ≥ (22)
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
theorem sbox_21_0_2 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (q + u + j) ≤ (31)
  · by_cases h1 : (v + u + j) ≥ (12)
    · by_cases h2 : (q + j) ≤ (21)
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
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (v + j) ≥ (24)
    · by_cases h5 : (v + u + j) ≥ (33)
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_0_3 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (q + u + j) ≤ (31)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 10)
    (ub : 21 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (q + v + u) ≥ (22)
  · by_cases h1 : (v + j) ≤ (9)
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
theorem sbox_21_0_5 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 21 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 21)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  by_cases h0 : (q + j) ≤ (21)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (22)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h3 : (q + u) ≤ (8)
      · refine ⟨0,2,-1,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_21_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 11 ≤ v ∧ v ≤ 11)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_21_0 (q v u j : ℤ)
    (hc : CanonicalBlock 21 11 14 3 4 18 10 11 q v u j)
    (ht : TailBelow q v u j 6 5 13 18)
    : HasCarry 21 22 11 (-11) 14 3 4 18 10 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_21_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_21_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_21_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_21_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_21_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_21_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_21_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_21_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_21 : Radices 21 22 463 5324 76031 11 (-11) 14 3 4 18 := by
  constructor <;> decide

private theorem numeric_digits_21_1 : Digits 22 463 5324 76031 6 5 13 18 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_21_1 : ValidFixed 21 1 22 11 (-11) 14 3 4 18 10 6 5 13 18 := by decide

private theorem numeric_digits_21_2 : Digits 22 463 5324 76031 12 11 6 13 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_21_2 : ValidFixed 21 2 22 11 (-11) 14 3 4 18 20 12 11 6 13 := by decide

theorem exact_small_21 : g 21 6 = 794873 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 21 6 = [0,1,22,463,5324,76031] from A369818.fifth_3 1)
  have hA : Admissible 21 (positivePrefix 21 5) 794873 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_21 numeric_digits_21_1 numeric_valid_21_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_21 numeric_digits_21_2 numeric_valid_21_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_21 numeric_digits_21_1
    (U₀ := 10) (J₀ := 11) (P := 10) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_21_1
  · intro q v u j hc' ht; exact Or.inl (scover_21_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_21

end A369819
