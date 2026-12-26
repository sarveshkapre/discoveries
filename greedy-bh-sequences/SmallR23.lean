module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_23_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (44)
  · by_cases h1 : (q + u) ≥ (20)
    · by_cases h2 : (q + u + j) ≥ (41)
      · by_cases h3 : (q + v + u) ≥ (23)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (17)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (35)
        · by_cases h6 : (j) ≤ (19)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (19)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≥ (26)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h9 : (v + u) ≥ (23)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h10 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h11 : (v + u + j) ≤ (39)
        · by_cases h12 : (v + u) ≤ (19)
          · by_cases h13 : (u + j) ≤ (35)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h14 : (q) ≤ (11)
          · by_cases h15 : (v + j) ≥ (26)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h16 : (v + u + j) ≥ (36)
    · by_cases h17 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h18 : (q + v + u) ≥ (24)
        · by_cases h19 : (q + v + j) ≥ (16)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h20 : (v + j) ≥ (26)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h21 : (v + u) ≤ (19)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h22 : (q + v + u + j) ≥ (21)
      · by_cases h23 : (q + v + j) ≥ (17)
        · by_cases h24 : (v + u) ≤ (19)
          · by_cases h25 : (q + j) ≥ (13)
            · by_cases h26 : (u) ≤ (15)
              · by_cases h27 : (q + u + j) ≥ (17)
                · by_cases h28 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h29 : (u + j) ≤ (11)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h30 : (q + v) ≥ (8)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h31 : (q + u) ≤ (22)
              · by_cases h32 : (v + u + j) ≥ (13)
                · by_cases h33 : (q) ≤ (11)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h34 : (v + u + j) ≤ (16)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h35 : (q + u) ≥ (21)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h36 : (v + j) ≤ (11)
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h37 : (q + v) ≥ (8)
            · by_cases h38 : (q + v + u + j) ≥ (32)
              · by_cases h39 : (q + v + u) ≥ (24)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h40 : (q + u) ≤ (22)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h41 : (u + j) ≥ (25)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h42 : (q + u) ≤ (22)
          · by_cases h43 : (v + u + j) ≥ (13)
            · by_cases h44 : (q + u + j) ≤ (34)
              · by_cases h45 : (q) ≤ (11)
                · by_cases h46 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h47 : (v) ≤ (2)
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
          · by_cases h48 : (j) ≤ (8)
            · by_cases h49 : (v + j) ≤ (11)
              · by_cases h50 : (q + v + u) ≥ (24)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h51 : (v + u) ≤ (18)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h52 : (q + v) ≥ (8)
                · by_cases h53 : (q + v + j) ≥ (16)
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
      · by_cases h54 : (j) ≤ (7)
        · by_cases h55 : (u + j) ≤ (12)
          · by_cases h56 : (v + j) ≤ (11)
            · by_cases h57 : (v + u + j) ≤ (16)
              · by_cases h58 : (q + v + u) ≥ (2)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h59 : (v + u + j) ≥ (13)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h60 : (q + j) ≤ (9)
                · refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h61 : (q + v + u) ≤ (11)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h62 : (q + v + j) ≥ (16)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
          · by_cases h63 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h64 : (u) ≤ (11)
          · by_cases h65 : (q + u) ≤ (11)
            · by_cases h66 : (v + u) ≤ (11)
              · by_cases h67 : (q + v + u) ≤ (11)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h68 : (v + u + j) ≥ (13)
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
theorem sbox_23_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (q + v + u) ≥ (24)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (q + u + j) ≥ (17)
  · by_cases h1 : (q + j) ≥ (13)
    · by_cases h2 : (v + u + j) ≤ (39)
      · by_cases h3 : (v + u) ≤ (19)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + v + u) ≥ (24)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (q) ≤ (11)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h6 : (q) ≤ (11)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,2,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h7 : (q) ≤ (11)
    · by_cases h8 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + v + j) ≥ (16)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,1,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 14)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (32)
  · by_cases h1 : (q + v + u) ≥ (24)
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
theorem sbox_23_1_4 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (v + u + j) ≤ (8)
  · by_cases h1 : (v + u) ≤ (4)
    · refine ⟨2,-1,0,-2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (31)
    · by_cases h3 : (u) ≤ (15)
      · by_cases h4 : (v + j) ≥ (2)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (v + j) ≤ (10)
        · by_cases h6 : (q + u + j) ≥ (35)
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
theorem sbox_23_1_5 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_1_6 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_1_7 (q v u j : ℤ)
    (qb : 15 ≤ q ∧ q ≤ 15)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_23_1 (q v u j : ℤ)
    (hc : CanonicalBlock 23 12 15 4 4 20 11 12 q v u j)
    : HasCarry 23 24 12 (-12) 15 4 4 20 11 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_23_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_23_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_23_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_23_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_23_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_23_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_23_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_23_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_23_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  by_cases h0 : (v + u + j) ≥ (48)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (36)
    · by_cases h2 : (q + v) ≤ (10)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (24)
        · by_cases h4 : (j) ≤ (18)
          · by_cases h5 : (u) ≥ (12)
            · by_cases h6 : (v + u) ≥ (23)
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≤ (20)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (q + j) ≤ (23)
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h9 : (v + j) ≥ (26)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h10 : (v + u + j) ≥ (13)
      · by_cases h11 : (q + u + j) ≤ (33)
        · by_cases h12 : (q + u) ≤ (21)
          · by_cases h13 : (q + j) ≤ (22)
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
          · by_cases h17 : (v + j) ≤ (10)
            · by_cases h18 : (j) ≤ (7)
              · by_cases h19 : (q + v + u) ≥ (24)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h20 : (q + v) ≥ (8)
              · by_cases h21 : (q + v + j) ≥ (16)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (v + u) ≥ (25)
                  · by_cases h23 : (q + j) ≤ (9)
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
      · by_cases h24 : (j) ≤ (6)
        · by_cases h25 : (q + v + u) ≥ (2)
          · by_cases h26 : (v + j) ≤ (10)
            · by_cases h27 : (u + j) ≤ (11)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h28 : (q + u + j) ≤ (8)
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
theorem sbox_23_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  by_cases h0 : (u + j) ≥ (25)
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
theorem sbox_23_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 17)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  by_cases h0 : (u + j) ≥ (25)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (13)
    · by_cases h2 : (q + j) ≤ (22)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (10)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 18 ≤ u ∧ u ≤ 18)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  by_cases h0 : (q + v + u) ≥ (24)
  · by_cases h1 : (v + j) ≤ (10)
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
theorem sbox_23_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 23)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  by_cases h0 : (q + j) ≤ (22)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (24)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_23_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 11 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 11)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_23_0 (q v u j : ℤ)
    (hc : CanonicalBlock 23 12 15 4 4 20 11 12 q v u j)
    (ht : TailBelow q v u j 4 5 18 6)
    : HasCarry 23 24 12 (-12) 15 4 4 20 12 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_23_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_23_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_23_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_23_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_23_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_23_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_23_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_23_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_23 : Radices 23 24 553 6912 106008 12 (-12) 15 4 4 20 := by
  constructor <;> decide

private theorem numeric_digits_23_1 : Digits 24 553 6912 106008 4 5 18 6 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_23_1 : ValidFixed 23 1 24 12 (-12) 15 4 4 20 12 4 5 18 6 := by decide

private theorem numeric_digits_23_2 : Digits 24 553 6912 106008 8 11 13 11 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_23_2 : ValidFixed 23 2 24 12 (-12) 15 4 4 20 24 8 11 13 11 := by decide

theorem exact_small_23 : g 23 6 = 1302947 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 23 6 = [0,1,24,553,6912,106008] from A369818.fifth_5 1)
  have hA : Admissible 23 (positivePrefix 23 5) 1302947 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_23 numeric_digits_23_1 numeric_valid_23_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_23 numeric_digits_23_2 numeric_valid_23_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_23 numeric_digits_23_1
    (U₀ := 11) (J₀ := 12) (P := 12) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_23_1
  · intro q v u j hc' ht; exact Or.inl (scover_23_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_23

end A369819
