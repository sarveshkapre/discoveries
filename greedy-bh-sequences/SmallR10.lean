module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (v + u + j) ≥ (17)
  · by_cases h1 : (q + v) ≤ (5)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (12)
      · by_cases h3 : (q + v + u) ≥ (10)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (u + j) ≥ (12)
    · by_cases h5 : (q + v) ≤ (5)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + u + j) ≤ (16)
        · by_cases h7 : (q + u) ≤ (10)
          · by_cases h8 : (q + j) ≤ (11)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h9 : (v + u) ≤ (7)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (v + j) ≥ (6)
          · by_cases h11 : (q + v + j) ≥ (12)
            · by_cases h12 : (v + u) ≥ (4)
              · by_cases h13 : (q + v + u) ≥ (10)
                · by_cases h14 : (v + u + j) ≥ (13)
                  · by_cases h15 : (q + v + u + j) ≥ (19)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h16 : (q + u) ≥ (10)
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h17 : (q + v + u + j) ≥ (19)
      · by_cases h18 : (v + j) ≥ (6)
        · by_cases h19 : (q + v + j) ≥ (12)
          · by_cases h20 : (v + u) ≥ (4)
            · by_cases h21 : (q + v + u) ≥ (10)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h22 : (q + v + u) ≤ (5)
        · by_cases h23 : (q + j) ≤ (6)
          · by_cases h24 : (u + j) ≤ (6)
            · by_cases h25 : (q + u + j) ≤ (6)
              · by_cases h26 : (v + j) ≤ (6)
                · by_cases h27 : (q + v + j) ≤ (6)
                  · by_cases h28 : (v + u + j) ≤ (6)
                    · by_cases h29 : (q + v + u + j) ≤ (6)
                      · refine ⟨0,0,0,0,?_⟩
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
                · refine ⟨0,0,0,1,?_⟩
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
        · by_cases h30 : (q + v + j) ≤ (6)
          · by_cases h31 : (u + j) ≥ (2)
            · by_cases h32 : (q + v) ≤ (5)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h33 : (q + u) ≤ (10)
                · by_cases h34 : (v + u + j) ≥ (7)
                  · by_cases h35 : (q + v + u) ≥ (11)
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h36 : (q + u + j) ≥ (3)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h37 : (v + u + j) ≥ (7)
            · by_cases h38 : (q + u) ≤ (10)
              · by_cases h39 : (q + j) ≤ (11)
                · by_cases h40 : (q) ≤ (5)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h41 : (v + u + j) ≤ (11)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h42 : (q + v + u + j) ≥ (14)
                  · by_cases h43 : (q + v + j) ≥ (13)
                    · by_cases h44 : (q + u + j) ≥ (13)
                      · refine ⟨1,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h45 : (q + u + j) ≥ (14)
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (q + v) ≥ (3)
  · refine ⟨1,1,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (u + j) ≥ (12)
  · by_cases h1 : (q + v) ≤ (5)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≥ (12)
      · by_cases h3 : (q + v + u) ≥ (10)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (q + j) ≤ (4)
    · by_cases h5 : (q + u) ≤ (5)
      · by_cases h6 : (q + u + j) ≤ (5)
        · refine ⟨0,2,-1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h7 : (u) ≤ (2)
      · by_cases h8 : (q + v + j) ≥ (12)
        · by_cases h9 : (u + j) ≤ (10)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h10 : (q + j) ≥ (12)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h11 : (v + j) ≤ (9)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h12 : (q + j) ≤ (11)
        · by_cases h13 : (q) ≤ (5)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h14 : (v + j) ≥ (6)
            · refine ⟨1,2,-1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 6)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (q) ≤ (5)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + j) ≥ (6)
    · refine ⟨1,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_4 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (v + u + j) ≥ (13)
  · by_cases h1 : (v + j) ≥ (6)
    · by_cases h2 : (v + u) ≥ (4)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (q + u + j) ≥ (14)
    · by_cases h4 : (v + u) ≤ (6)
      · by_cases h5 : (v + j) ≤ (9)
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
theorem sbox_10_1_5 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_1_6 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  by_cases h0 : (v + j) ≥ (6)
  · by_cases h1 : (q + u + j) ≤ (16)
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
theorem sbox_10_1_7 (q v u j : ℤ)
    (qb : 7 ≤ q ∧ q ≤ 7)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_10_1 (q v u j : ℤ)
    (hc : CanonicalBlock 10 5 7 1 2 3 5 6 q v u j)
    : HasCarry 10 11 5 6 7 1 2 3 4 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_10_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_10_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_10_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_10_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_10_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_10_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_10_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_10_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (u + j) ≥ (12)
  · by_cases h1 : (q + v) ≤ (4)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (12)
      · by_cases h3 : (q + v + u) ≥ (10)
        · by_cases h4 : (q + v + u + j) ≥ (19)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h5 : (q + j) ≤ (10)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h6 : (v + u + j) ≥ (17)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h7 : (q + u) ≤ (9)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h8 : (u + j) ≥ (13)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,0,-1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h9 : (v + u + j) ≥ (7)
    · by_cases h10 : (v + j) ≥ (2)
      · by_cases h11 : (q + u) ≤ (9)
        · by_cases h12 : (v + u) ≥ (1)
          · by_cases h13 : (q + j) ≤ (10)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h14 : (q + v + u) ≤ (4)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h15 : (v + u) ≥ (12)
          · by_cases h16 : (v + u + j) ≥ (13)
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
    · by_cases h17 : (q + v + u + j) ≥ (4)
      · by_cases h18 : (q + u + j) ≥ (3)
        · by_cases h19 : (q + v + j) ≥ (2)
          · by_cases h20 : (q + v + u) ≥ (1)
            · by_cases h21 : (q + j) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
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
        · by_cases h22 : (v + u) ≥ (3)
          · refine ⟨0,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (u + j) ≥ (12)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (5)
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
    · by_cases h4 : (v + u + j) ≥ (7)
      · by_cases h5 : (q + j) ≤ (10)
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
theorem sbox_10_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (v + u + j) ≥ (7)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (q + v) ≤ (4)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,2,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 10 ≤ u ∧ u ≤ 10)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 10)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · by_cases h1 : (q + j) ≤ (10)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u + j) ≥ (12)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · refine ⟨0,2,-1,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_10_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_10_0 (q v u j : ℤ)
    (hc : CanonicalBlock 10 5 7 1 2 3 5 6 q v u j)
    (ht : TailBelow q v u j 2 1 2 9)
    : HasCarry 10 11 5 6 7 1 2 3 5 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_10_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_10_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_10_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_10_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_10_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_10_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_10_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_10_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_10 : Radices 10 11 111 616 4448 5 6 7 1 2 3 := by
  constructor <;> decide

private theorem numeric_digits_10_1 : Digits 11 111 616 4448 2 1 2 9 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_10_1 : ValidFixed 10 1 11 5 6 7 1 2 3 5 2 1 2 9 := by decide

private theorem numeric_digits_10_2 : Digits 11 111 616 4448 4 2 5 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_10_2 : ValidFixed 10 2 11 5 6 7 1 2 3 10 4 2 5 7 := by decide

theorem exact_small_10 : g 10 6 = 23614 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 10 6 = [0,1,11,111,616,4448] from A369818.small_10)
  have hA : Admissible 10 (positivePrefix 10 5) 23614 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_10 numeric_digits_10_1 numeric_valid_10_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_10 numeric_digits_10_2 numeric_valid_10_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_10 numeric_digits_10_1
    (U₀ := 5) (J₀ := 6) (P := 5) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_10_1
  · intro q v u j hc' ht; exact Or.inl (scover_10_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_10

end A369819
