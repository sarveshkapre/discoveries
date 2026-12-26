module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_24_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (54)
  · by_cases h1 : (u + j) ≤ (45)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (51)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (51)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (v + u + j) ≥ (38)
    · by_cases h5 : (q + v) ≤ (11)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + v + j) ≥ (26)
        · by_cases h7 : (q + v + u) ≥ (24)
          · by_cases h8 : (q + v + u + j) ≥ (42)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,1,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h9 : (q + v + u + j) ≥ (42)
      · by_cases h10 : (v + j) ≥ (11)
        · by_cases h11 : (q + v + j) ≥ (26)
          · by_cases h12 : (v + u) ≥ (9)
            · by_cases h13 : (q + v + u) ≥ (24)
              · by_cases h14 : (q + v) ≥ (8)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h15 : (u) ≤ (14)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (j) ≤ (17)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h17 : (q + v + u + j) ≥ (30)
        · by_cases h18 : (q + u) ≤ (23)
          · by_cases h19 : (q + j) ≤ (24)
            · by_cases h20 : (q + u + j) ≤ (36)
              · by_cases h21 : (q) ≤ (11)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (v + u + j) ≤ (24)
                  · by_cases h23 : (v + u) ≤ (19)
                    · by_cases h24 : (v + j) ≤ (20)
                      · by_cases h25 : (u + j) ≤ (20)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · by_cases h26 : (v) ≤ (2)
                          · refine ⟨1,-1,1,1,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨1,0,1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h27 : (q + v) ≥ (20)
                    · by_cases h28 : (v) ≥ (6)
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · by_cases h29 : (q + u) ≥ (21)
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨2,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h30 : (q + v) ≤ (11)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h31 : (u) ≤ (14)
              · by_cases h32 : (q + v + j) ≥ (27)
                · by_cases h33 : (q + u + j) ≥ (26)
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h34 : (u + j) ≤ (20)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h35 : (q + v + u) ≤ (11)
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,2,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h36 : (v + j) ≤ (20)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h37 : (u + j) ≥ (26)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h38 : (q + u + j) ≥ (27)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h39 : (u + j) ≤ (21)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h40 : (v + u) ≥ (26)
                · by_cases h41 : (v + u + j) ≥ (27)
                  · refine ⟨0,2,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h42 : (u + j) ≥ (26)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h43 : (v + u) ≤ (19)
            · by_cases h44 : (v + j) ≤ (20)
              · by_cases h45 : (q + v + u + j) ≥ (6)
                · by_cases h46 : (u + j) ≤ (20)
                  · by_cases h47 : (v + u + j) ≤ (24)
                    · by_cases h48 : (u) ≤ (15)
                      · by_cases h49 : (j) ≤ (16)
                        · by_cases h50 : (q + v + j) ≥ (2)
                          · by_cases h51 : (q + u + j) ≥ (2)
                            · by_cases h52 : (q + v + u) ≥ (1)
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
                        · by_cases h53 : (q + u) ≤ (11)
                          · by_cases h54 : (q + v + u) ≤ (11)
                            · refine ⟨0,0,0,1,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨1,1,-1,0,?_⟩
                              unfold CarryBudget mass
                              omega
                          · refine ⟨1,-1,1,1,?_⟩
                            unfold CarryBudget mass
                            omega
                      · by_cases h55 : (q + v) ≤ (11)
                        · by_cases h56 : (q + v + j) ≤ (12)
                          · refine ⟨0,0,1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨1,1,0,-1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨1,1,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h57 : (q + u) ≤ (23)
                    · by_cases h58 : (q + j) ≤ (24)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h59 : (q + u) ≤ (11)
                        · by_cases h60 : (q + v + u) ≤ (11)
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                          · omega
                        · refine ⟨1,-1,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h61 : (q + v + j) ≤ (12)
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h62 : (q + j) ≤ (24)
                · by_cases h63 : (v + u) ≥ (1)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h64 : (q + v + u) ≤ (11)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h65 : (q + v) ≤ (11)
              · by_cases h66 : (v + j) ≤ (12)
                · by_cases h67 : (q + v + j) ≤ (12)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h68 : (q + u) ≤ (23)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 24 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (30)
  · by_cases h1 : (q + u + j) ≥ (27)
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
theorem sbox_24_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (42)
  · by_cases h1 : (q + v + u) ≥ (24)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≤ (24)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u) ≤ (18)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (30)
    · by_cases h5 : (q + j) ≤ (24)
      · by_cases h6 : (q) ≤ (11)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h7 : (q + v + u) ≥ (25)
          · by_cases h8 : (q + v + j) ≥ (25)
            · by_cases h9 : (v + u + j) ≥ (16)
              · refine ⟨1,2,-1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h10 : (q + u + j) ≥ (26)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h11 : (u + j) ≤ (20)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + j) ≤ (20)
      · by_cases h13 : (v + u + j) ≤ (24)
        · by_cases h14 : (v + u) ≤ (19)
          · by_cases h15 : (q + u + j) ≥ (2)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,-1,?_⟩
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
theorem sbox_24_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 15)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 12 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (q + u + j) ≥ (27)
  · by_cases h1 : (v + u + j) ≥ (27)
    · by_cases h2 : (q + v + u + j) ≥ (42)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u) ≥ (21)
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
theorem sbox_24_1_4 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (v + u + j) ≥ (27)
  · by_cases h1 : (v + j) ≥ (11)
    · by_cases h2 : (v + u) ≥ (9)
      · by_cases h3 : (q + u + j) ≤ (60)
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
  · by_cases h4 : (q + u + j) ≥ (27)
    · by_cases h5 : (v + u) ≤ (17)
      · by_cases h6 : (v + j) ≤ (20)
        · by_cases h7 : (v) ≤ (2)
          · refine ⟨1,-1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h8 : (v + j) ≥ (11)
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h9 : (u + j) ≤ (20)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,1,0,?_⟩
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
theorem sbox_24_1_5 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 24 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_1_6 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  by_cases h0 : (q + u + j) ≤ (35)
  · by_cases h1 : (v + j) ≥ (11)
    · by_cases h2 : (q + u) ≤ (18)
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_1_7 (q v u j : ℤ)
    (qb : 16 ≤ q ∧ q ≤ 16)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_24_1 (q v u j : ℤ)
    (hc : CanonicalBlock 24 12 16 4 4 5 12 13 q v u j)
    : HasCarry 24 25 12 13 16 4 4 5 12 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_24_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_24_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_24_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_24_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_24_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_24_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_24_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_24_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 0 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (v + u + j) ≥ (38)
  · by_cases h1 : (q + v) ≤ (10)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (13)
      · by_cases h3 : (v + u) ≥ (24)
        · by_cases h4 : (q + j) ≤ (24)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (u + j) ≤ (44)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (v + j) ≥ (27)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (q + u + j) ≤ (35)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h8 : (v + j) ≥ (27)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h9 : (q + v + u + j) ≥ (30)
    · by_cases h10 : (q + u + j) ≤ (35)
      · by_cases h11 : (q + u) ≤ (22)
        · by_cases h12 : (q + j) ≤ (23)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h13 : (q + v + j) ≥ (27)
            · by_cases h14 : (q + u + j) ≥ (26)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h15 : (v + j) ≥ (27)
                · refine ⟨0,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h16 : (u + j) ≥ (26)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h17 : (q + u + j) ≥ (27)
          · by_cases h18 : (q + v + u) ≥ (24)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (v + u) ≥ (26)
            · refine ⟨0,2,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h20 : (v + u + j) ≥ (14)
      · by_cases h21 : (q + u) ≤ (22)
        · by_cases h22 : (q + j) ≤ (23)
          · by_cases h23 : (v + j) ≥ (2)
            · by_cases h24 : (v + u) ≥ (1)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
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
      · by_cases h25 : (q + v + u + j) ≥ (6)
        · by_cases h26 : (q + v + j) ≥ (2)
          · by_cases h27 : (q + u + j) ≥ (2)
            · by_cases h28 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,2,-1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (u + j) ≥ (26)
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
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 19)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (v + u + j) ≥ (14)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 11)
    (ub : 24 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (30)
  · refine ⟨0,2,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 24 ≤ u ∧ u ≤ 24)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 0 ≤ u ∧ u ≤ 11)
    (jb : 0 ≤ j ∧ j ≤ 24)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  by_cases h0 : (q + j) ≤ (23)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≤ (9)
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_24_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 12 ≤ v ∧ v ≤ 12)
    (ub : 12 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 12)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_24_0 (q v u j : ℤ)
    (hc : CanonicalBlock 24 12 16 4 4 5 12 13 q v u j)
    (ht : TailBelow q v u j 4 2 5 20)
    : HasCarry 24 25 12 13 16 4 4 5 13 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_24_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_24_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_24_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_24_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_24_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_24_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_24_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_24_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_24 : Radices 24 25 601 7525 122909 12 13 16 4 4 5 := by
  constructor <;> decide

private theorem numeric_digits_24_1 : Digits 25 601 7525 122909 4 2 5 20 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_24_1 : ValidFixed 24 1 25 12 13 16 4 4 5 13 4 2 5 20 := by decide

private theorem numeric_digits_24_2 : Digits 25 601 7525 122909 8 4 11 15 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_24_2 : ValidFixed 24 2 25 12 13 16 4 4 5 26 8 4 11 15 := by decide

theorem exact_small_24 : g 24 6 = 1629264 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 24 6 = [0,1,25,601,7525,122909] from A369818.fifth_0 2)
  have hA : Admissible 24 (positivePrefix 24 5) 1629264 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_24 numeric_digits_24_1 numeric_valid_24_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_24 numeric_digits_24_2 numeric_valid_24_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_24 numeric_digits_24_1
    (U₀ := 12) (J₀ := 13) (P := 13) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_24_1
  · intro q v u j hc' ht; exact Or.inl (scover_24_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_24

end A369819
