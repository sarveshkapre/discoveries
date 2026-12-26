module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_29_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55)
  · by_cases h1 : (q + u) ≥ (25)
    · by_cases h2 : (q + u + j) ≥ (51)
      · by_cases h3 : (q + v + u) ≥ (29)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (22)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (44)
        · by_cases h6 : (j) ≤ (24)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (24)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≥ (32)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h9 : (v + u) ≥ (29)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h10 : (v + u + j) ≤ (49)
      · by_cases h11 : (v + u) ≤ (24)
        · by_cases h12 : (u + j) ≤ (44)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h13 : (q + v) ≤ (14)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (q) ≤ (14)
          · by_cases h15 : (v + j) ≥ (32)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h16 : (v + u + j) ≥ (45)
    · by_cases h17 : (q + v) ≤ (14)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h18 : (q + v + u) ≥ (30)
        · by_cases h19 : (q + v + j) ≥ (20)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h20 : (v + j) ≥ (32)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h21 : (v + u) ≤ (24)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h22 : (q + v + u + j) ≥ (26)
      · by_cases h23 : (q + v + j) ≥ (21)
        · by_cases h24 : (v + u) ≤ (24)
          · by_cases h25 : (q + j) ≥ (16)
            · by_cases h26 : (u) ≤ (19)
              · by_cases h27 : (q + u + j) ≥ (21)
                · by_cases h28 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h29 : (u + j) ≤ (14)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h30 : (q + v) ≥ (10)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h31 : (q + u) ≤ (28)
              · by_cases h32 : (v + u + j) ≥ (16)
                · by_cases h33 : (q) ≤ (14)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h34 : (v + u + j) ≤ (20)
                    · refine ⟨1,0,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h35 : (q + u) ≥ (26)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h36 : (v + j) ≤ (14)
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h37 : (q + v) ≥ (10)
            · by_cases h38 : (q + v + u + j) ≥ (40)
              · by_cases h39 : (q + v + u) ≥ (30)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h40 : (q + u) ≤ (28)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h41 : (u + j) ≥ (31)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h42 : (q + u) ≤ (28)
          · by_cases h43 : (v + u + j) ≥ (16)
            · by_cases h44 : (q + u + j) ≤ (43)
              · by_cases h45 : (q) ≤ (14)
                · by_cases h46 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h47 : (v) ≤ (3)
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
          · by_cases h48 : (j) ≤ (10)
            · by_cases h49 : (v + j) ≤ (14)
              · by_cases h50 : (q + v + u) ≥ (30)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h51 : (v + u) ≤ (23)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h52 : (q + v) ≥ (10)
                · by_cases h53 : (q + v + j) ≥ (20)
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
      · by_cases h54 : (j) ≤ (9)
        · by_cases h55 : (u + j) ≤ (15)
          · by_cases h56 : (v + j) ≤ (14)
            · by_cases h57 : (v + u + j) ≤ (20)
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
            · by_cases h59 : (v + u + j) ≥ (16)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h60 : (q + j) ≤ (12)
                · refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h61 : (q + v + u) ≤ (14)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h62 : (q + v + j) ≥ (20)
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
        · by_cases h64 : (u) ≤ (14)
          · by_cases h65 : (q + u) ≤ (14)
            · by_cases h66 : (v + u) ≤ (14)
              · by_cases h67 : (q + v + u) ≤ (14)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h68 : (v + u + j) ≥ (16)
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
theorem sbox_29_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 14)
    (ub : 29 ≤ u ∧ u ≤ 29)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (q + v + u) ≥ (30)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 15 ≤ v ∧ v ≤ 15)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (q + u + j) ≥ (21)
  · by_cases h1 : (q + j) ≥ (16)
    · by_cases h2 : (v + u + j) ≤ (49)
      · by_cases h3 : (v + u) ≤ (24)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q + v + u) ≥ (30)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (q) ≤ (14)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h6 : (q) ≤ (14)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,2,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h7 : (q) ≤ (14)
    · by_cases h8 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h9 : (q + v + j) ≥ (20)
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
theorem sbox_29_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 15 ≤ v ∧ v ≤ 15)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40)
  · by_cases h1 : (q + v + u) ≥ (30)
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
theorem sbox_29_1_4 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (v + u + j) ≤ (10)
  · by_cases h1 : (v + u) ≤ (5)
    · refine ⟨2,-1,0,-2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (v + u + j) ≤ (39)
    · by_cases h3 : (u) ≤ (19)
      · by_cases h4 : (v + j) ≥ (2)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h5 : (v + j) ≤ (13)
        · by_cases h6 : (q + u + j) ≥ (43)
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
theorem sbox_29_1_5 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 29 ≤ u ∧ u ≤ 29)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_1_6 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_1_7 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_29_1 (q v u j : ℤ)
    (hc : CanonicalBlock 29 15 19 5 5 25 14 15 q v u j)
    : HasCarry 29 30 15 (-15) 19 5 5 25 14 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_29_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_29_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_29_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_29_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_29_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_29_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_29_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_29_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_29_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  by_cases h0 : (v + u + j) ≥ (60)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45)
    · by_cases h2 : (q + v) ≤ (13)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30)
        · by_cases h4 : (j) ≤ (23)
          · by_cases h5 : (u) ≥ (15)
            · by_cases h6 : (v + u) ≥ (29)
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≤ (26)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h8 : (v + j) ≥ (32)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h9 : (v + u + j) ≥ (16)
      · by_cases h10 : (q + u + j) ≤ (42)
        · by_cases h11 : (q + u) ≤ (27)
          · by_cases h12 : (q + j) ≤ (28)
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
          · by_cases h16 : (v + j) ≤ (13)
            · by_cases h17 : (j) ≤ (9)
              · by_cases h18 : (q + v + u) ≥ (30)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h19 : (q + v) ≥ (10)
              · by_cases h20 : (q + v + j) ≥ (20)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h21 : (v + u) ≥ (31)
                  · by_cases h22 : (q + j) ≤ (12)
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
      · by_cases h23 : (j) ≤ (8)
        · by_cases h24 : (q + v + u) ≥ (2)
          · by_cases h25 : (v + j) ≤ (13)
            · by_cases h26 : (u + j) ≤ (14)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h27 : (q + u + j) ≤ (11)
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
theorem sbox_29_0_1 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  by_cases h0 : (u + j) ≥ (31)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14)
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
    · by_cases h4 : (q + v + u) ≤ (13)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (27)
        · by_cases h6 : (q + j) ≤ (28)
          · by_cases h7 : (v + u + j) ≥ (16)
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
theorem sbox_29_0_2 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  by_cases h0 : (u + j) ≥ (31)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (16)
    · by_cases h2 : (q + j) ≤ (28)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (13)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_0_3 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 7 ≤ v ∧ v ≤ 7)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 14)
    (ub : 29 ≤ u ∧ u ≤ 29)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  by_cases h0 : (q + v + u) ≥ (30)
  · by_cases h1 : (v + j) ≤ (13)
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
theorem sbox_29_0_5 (q v u j : ℤ)
    (qb : 5 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 6)
    (ub : 29 ≤ u ∧ u ≤ 29)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 15 ≤ v ∧ v ≤ 15)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 29)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  by_cases h0 : (q + j) ≤ (28)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (30)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_29_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 4)
    (vb : 15 ≤ v ∧ v ≤ 15)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_29_0 (q v u j : ℤ)
    (hc : CanonicalBlock 29 15 19 5 5 25 14 15 q v u j)
    (ht : TailBelow q v u j 5 7 23 7)
    : HasCarry 29 30 15 (-15) 19 5 5 25 15 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_29_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_29_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_29_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_29_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_29_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_29_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_29_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_29_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_29 : Radices 29 30 871 13500 261030 15 (-15) 19 5 5 25 := by
  constructor <;> decide

private theorem numeric_digits_29_1 : Digits 30 871 13500 261030 5 7 23 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_29_1 : ValidFixed 29 1 30 15 (-15) 19 5 5 25 15 5 7 23 7 := by decide

private theorem numeric_digits_29_2 : Digits 30 871 13500 261030 11 0 2 28 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_29_2 : ValidFixed 29 2 30 15 (-15) 19 5 5 25 30 11 0 2 28 := by decide

theorem exact_small_29 : g 29 6 = 3989744 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 29 6 = [0,1,30,871,13500,261030] from A369818.fifth_5 2)
  have hA : Admissible 29 (positivePrefix 29 5) 3989744 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_29 numeric_digits_29_1 numeric_valid_29_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_29 numeric_digits_29_2 numeric_valid_29_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_29 numeric_digits_29_1
    (U₀ := 14) (J₀ := 15) (P := 15) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_29_1
  · intro q v u j hc' ht; exact Or.inl (scover_29_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_29

end A369819
