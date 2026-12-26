module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (33)
  · by_cases h1 : (q + u) ≥ (15)
    · by_cases h2 : (q + u + j) ≥ (31)
      · by_cases h3 : (q + v + u) ≥ (17)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (12)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (26)
        · by_cases h6 : (j) ≤ (14)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (14)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≥ (20)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h9 : (v + u) ≥ (17)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h10 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h11 : (v + u + j) ≤ (29)
        · by_cases h12 : (v + u) ≤ (14)
          · by_cases h13 : (u + j) ≤ (26)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h14 : (q) ≤ (8)
          · by_cases h15 : (v + j) ≥ (20)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h16 : (v + u + j) ≥ (27)
    · by_cases h17 : (q + v) ≤ (8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h18 : (q + v + u) ≥ (18)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h19 : (v + j) ≥ (20)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h20 : (v + u) ≤ (14)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h21 : (q + v + u + j) ≥ (16)
      · by_cases h22 : (q + v + j) ≥ (13)
        · by_cases h23 : (v + u) ≤ (14)
          · by_cases h24 : (q + j) ≥ (10)
            · by_cases h25 : (u) ≤ (11)
              · by_cases h26 : (q + u + j) ≥ (13)
                · by_cases h27 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h28 : (u + j) ≤ (8)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h29 : (q + v) ≥ (6)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h30 : (q + u) ≤ (16)
              · by_cases h31 : (v + u + j) ≥ (10)
                · by_cases h32 : (q) ≤ (8)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h33 : (v + u + j) ≤ (12)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h34 : (v + j) ≤ (8)
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h35 : (q + v) ≥ (6)
            · by_cases h36 : (q + v + u + j) ≥ (24)
              · by_cases h37 : (q + v + u) ≥ (18)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h38 : (q + u) ≤ (16)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h39 : (u + j) ≥ (19)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h40 : (q + u) ≤ (16)
          · by_cases h41 : (v + u + j) ≥ (10)
            · by_cases h42 : (q + u + j) ≤ (25)
              · by_cases h43 : (q) ≤ (8)
                · by_cases h44 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h45 : (v) ≤ (1)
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
          · by_cases h46 : (j) ≤ (6)
            · by_cases h47 : (v + j) ≤ (8)
              · by_cases h48 : (q + v + u) ≥ (18)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h49 : (v + u) ≤ (13)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h50 : (q + v) ≥ (6)
                · by_cases h51 : (q + v + j) ≥ (12)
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
      · by_cases h52 : (j) ≤ (5)
        · by_cases h53 : (u + j) ≤ (9)
          · by_cases h54 : (v + j) ≤ (8)
            · by_cases h55 : (v + u + j) ≤ (12)
              · by_cases h56 : (q + v + u) ≥ (2)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h57 : (v + u + j) ≥ (10)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h58 : (q + j) ≤ (6)
                · refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h59 : (q + v) ≥ (7)
                  · by_cases h60 : (q + v + j) ≥ (12)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
          · by_cases h61 : (v + j) ≤ (9)
            · by_cases h62 : (q + v + j) ≤ (9)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h63 : (u) ≤ (8)
          · by_cases h64 : (q + u) ≤ (8)
            · by_cases h65 : (v + u) ≤ (8)
              · by_cases h66 : (q + v + u) ≤ (8)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h67 : (v + u + j) ≥ (10)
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
theorem sbox_17_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 17 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (q + v + u) ≥ (18)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (q + u + j) ≤ (6)
  · refine ⟨0,2,-1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≥ (10)
    · by_cases h2 : (v + u + j) ≤ (29)
      · by_cases h3 : (q + u + j) ≥ (13)
        · by_cases h4 : (v + u) ≤ (14)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + v + u) ≥ (18)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (u + j) ≤ (8)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (q) ≤ (8)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h8 : (q) ≤ (8)
      · by_cases h9 : (u + j) ≥ (1)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h10 : (u) ≤ (3)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 10)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (24)
  · by_cases h1 : (q + v + u) ≥ (18)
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
theorem sbox_17_1_4 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (v + u + j) ≤ (6)
  · by_cases h1 : (v + u) ≤ (3)
    · refine ⟨2,-1,0,-2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≥ (23)
    · by_cases h3 : (v + j) ≤ (7)
      · by_cases h4 : (q + u + j) ≥ (27)
        · refine ⟨2,-1,1,-2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (u + j) ≥ (20)
        · by_cases h6 : (v + u + j) ≥ (22)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h7 : (v + j) ≥ (2)
      · by_cases h8 : (u + j) ≤ (26)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,-1,1,-1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_5 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 17 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_6 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_1_7 (q v u j : ℤ)
    (qb : 11 ≤ q ∧ q ≤ 11)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_17_1 (q v u j : ℤ)
    (hc : CanonicalBlock 17 9 11 3 3 15 8 9 q v u j)
    : HasCarry 17 18 9 (-9) 11 3 3 15 8 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_17_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_17_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_17_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_17_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_17_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_17_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_17_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_17_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 0 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  by_cases h0 : (v + u + j) ≥ (36)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (27)
    · by_cases h2 : (q + v) ≤ (7)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (18)
        · by_cases h4 : (q + j) ≤ (17)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (v + j) ≥ (20)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h6 : (v + j) ≤ (7)
      · by_cases h7 : (u + j) ≥ (2)
        · by_cases h8 : (q + v) ≤ (7)
          · by_cases h9 : (u) ≥ (1)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h10 : (q + u) ≤ (15)
            · by_cases h11 : (v + u + j) ≥ (10)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,2,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h12 : (q + v + u) ≥ (2)
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h13 : (u + j) ≥ (19)
        · by_cases h14 : (q + v) ≤ (7)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h15 : (q + u) ≤ (15)
            · by_cases h16 : (q + j) ≤ (16)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,-1,2,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,2,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h17 : (q + u) ≤ (15)
          · by_cases h18 : (q + j) ≤ (16)
            · by_cases h19 : (v + u + j) ≥ (10)
              · by_cases h20 : (v + u) ≥ (1)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h21 : (q + v + u) ≤ (7)
                · by_cases h22 : (j) ≥ (2)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h23 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,2,0,1,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 16)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  by_cases h0 : (u + j) ≥ (19)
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
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  by_cases h0 : (u + j) ≥ (19)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (10)
    · by_cases h2 : (q + j) ≤ (16)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (7)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 8)
    (ub : 17 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  by_cases h0 : (q + v + u) ≥ (18)
  · by_cases h1 : (v + j) ≤ (7)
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
theorem sbox_17_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 17 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 0 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 17)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  by_cases h0 : (q + j) ≤ (16)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (18)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_17_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 9 ≤ v ∧ v ≤ 9)
    (ub : 8 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_17_0 (q v u j : ℤ)
    (hc : CanonicalBlock 17 9 11 3 3 15 8 9 q v u j)
    (ht : TailBelow q v u j 2 4 14 4)
    : HasCarry 17 18 9 (-9) 11 3 3 15 9 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_17_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_17_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_17_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_17_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_17_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_17_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_17_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_17_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_17 : Radices 17 18 307 2916 33066 9 (-9) 11 3 3 15 := by
  constructor <;> decide

private theorem numeric_digits_17_1 : Digits 18 307 2916 33066 2 4 14 4 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_17_1 : ValidFixed 17 1 18 9 (-9) 11 3 3 15 9 2 4 14 4 := by decide

private theorem numeric_digits_17_2 : Digits 18 307 2916 33066 5 0 2 16 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_17_2 : ValidFixed 17 2 18 9 (-9) 11 3 3 15 18 5 0 2 16 := by decide

theorem exact_small_17 : g 17 6 = 304910 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 17 6 = [0,1,18,307,2916,33066] from A369818.fifth_5 0)
  have hA : Admissible 17 (positivePrefix 17 5) 304910 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_17 numeric_digits_17_1 numeric_valid_17_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_17 numeric_digits_17_2 numeric_valid_17_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_17 numeric_digits_17_1
    (U₀ := 8) (J₀ := 9) (P := 9) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_17_1
  · intro q v u j hc' ht; exact Or.inl (scover_17_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_17

end A369819
