module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_28_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (63)
  · by_cases h1 : (u + j) ≤ (53)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (60)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (59)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (v + u + j) ≥ (44)
    · by_cases h5 : (q + v) ≤ (13)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (q + v + j) ≥ (30)
        · by_cases h7 : (q + v + u) ≥ (28)
          · by_cases h8 : (q + v + u + j) ≥ (49)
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
    · by_cases h9 : (q + v + u + j) ≥ (49)
      · by_cases h10 : (v + j) ≥ (12)
        · by_cases h11 : (q + v + j) ≥ (30)
          · by_cases h12 : (v + u) ≥ (10)
            · by_cases h13 : (q + v + u) ≥ (28)
              · by_cases h14 : (q + v) ≥ (9)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h15 : (u) ≤ (17)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (j) ≤ (20)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h17 : (q + v + u + j) ≥ (35)
        · by_cases h18 : (q + u) ≤ (27)
          · by_cases h19 : (q + j) ≤ (28)
            · by_cases h20 : (q + u + j) ≤ (42)
              · by_cases h21 : (q) ≤ (13)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (v + u + j) ≤ (28)
                  · by_cases h23 : (v + u) ≤ (22)
                    · by_cases h24 : (v + j) ≤ (23)
                      · by_cases h25 : (u + j) ≤ (24)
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
                  · by_cases h27 : (q + v) ≥ (23)
                    · by_cases h28 : (v) ≥ (6)
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · by_cases h29 : (q + u) ≥ (25)
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨2,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h30 : (q + v) ≤ (13)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h31 : (q + u) ≥ (25)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h32 : (u) ≤ (17)
              · by_cases h33 : (q + v + j) ≥ (31)
                · by_cases h34 : (q + u + j) ≥ (31)
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h35 : (u + j) ≤ (24)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h36 : (v + j) ≥ (31)
                      · refine ⟨0,2,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h37 : (v + j) ≤ (23)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h38 : (u + j) ≥ (30)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h39 : (q + u + j) ≥ (32)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h40 : (u + j) ≤ (25)
              · refine ⟨1,1,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h41 : (v + u) ≥ (30)
                · by_cases h42 : (v + u + j) ≥ (31)
                  · refine ⟨0,2,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h43 : (u + j) ≥ (30)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h44 : (v + u) ≤ (22)
            · by_cases h45 : (v + j) ≤ (23)
              · by_cases h46 : (q + v + u + j) ≥ (7)
                · by_cases h47 : (v + u + j) ≤ (28)
                  · by_cases h48 : (u) ≤ (18)
                    · by_cases h49 : (j) ≤ (19)
                      · by_cases h50 : (u + j) ≤ (24)
                        · by_cases h51 : (q + u + j) ≥ (3)
                          · by_cases h52 : (q + v + j) ≥ (2)
                            · by_cases h53 : (q + v + u) ≥ (1)
                              · refine ⟨1,0,0,0,?_⟩
                                unfold CarryBudget mass
                                omega
                              · refine ⟨0,0,0,1,?_⟩
                                unfold CarryBudget mass
                                omega
                            · refine ⟨0,0,1,0,?_⟩
                              unfold CarryBudget mass
                              omega
                          · refine ⟨0,2,-1,-1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · by_cases h54 : (q + u) ≤ (13)
                        · by_cases h55 : (q + v + u) ≤ (13)
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                          · by_cases h56 : (q + j) ≤ (28)
                            · refine ⟨0,1,0,0,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨1,1,-1,0,?_⟩
                              unfold CarryBudget mass
                              omega
                        · refine ⟨1,-1,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h57 : (q + v) ≤ (13)
                      · by_cases h58 : (q + v + j) ≤ (14)
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · by_cases h59 : (q + u) ≤ (27)
                          · refine ⟨0,1,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · by_cases h60 : (q + v + u) ≥ (29)
                            · refine ⟨1,1,0,-1,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨1,-1,1,1,?_⟩
                              unfold CarryBudget mass
                              omega
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h61 : (q + j) ≤ (28)
                · by_cases h62 : (v + u) ≥ (1)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h63 : (q + v + u) ≤ (13)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h64 : (q + v) ≤ (13)
              · by_cases h65 : (v + j) ≤ (14)
                · by_cases h66 : (q + v + j) ≤ (14)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h67 : (q + u) ≤ (27)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h68 : (q + u) ≤ (27)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 28 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35)
  · by_cases h1 : (q + u + j) ≥ (32)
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
theorem sbox_28_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (49)
  · by_cases h1 : (q + v + u) ≥ (28)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + j) ≤ (28)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u) ≤ (21)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (35)
    · by_cases h5 : (q + j) ≤ (28)
      · by_cases h6 : (q) ≤ (13)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h7 : (q + v + u) ≥ (29)
          · by_cases h8 : (q + v + j) ≥ (29)
            · by_cases h9 : (v + u + j) ≥ (18)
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
      · by_cases h10 : (q + u + j) ≥ (31)
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h11 : (u + j) ≤ (24)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + j) ≤ (23)
      · by_cases h13 : (v + u + j) ≤ (28)
        · by_cases h14 : (v + u) ≤ (22)
          · by_cases h15 : (q + u + j) ≥ (3)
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
theorem sbox_28_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 18)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (q + u + j) ≥ (32)
  · by_cases h1 : (v + u + j) ≥ (31)
    · by_cases h2 : (q + v + u + j) ≥ (49)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + u) ≥ (25)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h4 : (q) ≤ (13)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_1_4 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (v + u + j) ≥ (31)
  · by_cases h1 : (v + j) ≥ (12)
    · by_cases h2 : (v + u) ≥ (10)
      · by_cases h3 : (q + u + j) ≤ (71)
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
  · by_cases h4 : (v + u) ≤ (1)
    · by_cases h5 : (q + j) ≥ (38)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h6 : (q + u + j) ≥ (32)
      · by_cases h7 : (v + u) ≤ (20)
        · by_cases h8 : (v + j) ≤ (23)
          · by_cases h9 : (v) ≤ (2)
            · refine ⟨1,-1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (v + j) ≥ (12)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h11 : (u + j) ≤ (24)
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
theorem sbox_28_1_5 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 28 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_1_6 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  by_cases h0 : (q + u + j) ≤ (42)
  · by_cases h1 : (v + j) ≥ (12)
    · by_cases h2 : (q + u) ≤ (22)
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
theorem sbox_28_1_7 (q v u j : ℤ)
    (qb : 19 ≤ q ∧ q ≤ 19)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_28_1 (q v u j : ℤ)
    (hc : CanonicalBlock 28 14 19 4 5 6 14 15 q v u j)
    : HasCarry 28 29 14 15 19 4 5 6 14 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_28_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_28_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_28_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_28_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_28_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_28_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_28_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_28_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  by_cases h0 : (v + u + j) ≥ (44)
  · by_cases h1 : (q + v) ≤ (12)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (15)
      · by_cases h3 : (v + u) ≥ (28)
        · by_cases h4 : (q + j) ≤ (28)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (u + j) ≤ (52)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h6 : (v + j) ≥ (31)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h7 : (v + j) ≥ (31)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h8 : (q + v + u + j) ≥ (35)
    · by_cases h9 : (q + u + j) ≤ (41)
      · by_cases h10 : (q + u) ≤ (26)
        · by_cases h11 : (q + j) ≤ (27)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q + v + j) ≥ (31)
            · by_cases h13 : (q + u + j) ≥ (31)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h14 : (v + j) ≥ (31)
                · refine ⟨0,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h15 : (q + u + j) ≥ (32)
          · by_cases h16 : (q + v + u) ≥ (28)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h17 : (v + u) ≥ (30)
            · refine ⟨0,2,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h18 : (v + u + j) ≥ (16)
      · by_cases h19 : (q + u) ≤ (26)
        · by_cases h20 : (q + j) ≤ (27)
          · by_cases h21 : (v + j) ≥ (2)
            · by_cases h22 : (v + u) ≥ (1)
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
      · by_cases h23 : (q + v + u + j) ≥ (7)
        · by_cases h24 : (q + u + j) ≥ (3)
          · by_cases h25 : (q + v + j) ≥ (2)
            · by_cases h26 : (q + v + u) ≥ (1)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,2,-1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  by_cases h0 : (u + j) ≥ (30)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (13)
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
    · by_cases h4 : (q + v + u) ≤ (12)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (26)
        · by_cases h6 : (q + j) ≤ (27)
          · by_cases h7 : (v + u + j) ≥ (16)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  by_cases h0 : (u + j) ≥ (30)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (16)
    · by_cases h2 : (q + j) ≤ (27)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≤ (12)
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 23 ≤ u ∧ u ≤ 23)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 28 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  by_cases h0 : (v + u + j) ≥ (31)
  · refine ⟨0,2,0,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 28 ≤ u ∧ u ≤ 28)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 28)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  by_cases h0 : (q + j) ≤ (27)
  · by_cases h1 : (u + j) ≥ (2)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,-1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + u) ≤ (11)
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_28_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 14 ≤ u ∧ u ≤ 14)
    (jb : 0 ≤ j ∧ j ≤ 14)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_28_0 (q v u j : ℤ)
    (hc : CanonicalBlock 28 14 19 4 5 6 14 15 q v u j)
    (ht : TailBelow q v u j 4 6 23 4)
    : HasCarry 28 29 14 15 19 4 5 6 15 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_28_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_28_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_28_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_28_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_28_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_28_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_28_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_28_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_28 : Radices 28 29 813 11803 227660 14 15 19 4 5 6 := by
  constructor <;> decide

private theorem numeric_digits_28_1 : Digits 29 813 11803 227660 4 6 23 4 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_28_1 : ValidFixed 28 1 29 14 15 19 4 5 6 15 4 6 23 4 := by decide

private theorem numeric_digits_28_2 : Digits 29 813 11803 227660 8 13 18 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_28_2 : ValidFixed 28 2 29 14 15 19 4 5 6 30 8 13 18 7 := by decide

theorem exact_small_28 : g 28 6 = 3467661 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 28 6 = [0,1,29,813,11803,227660] from A369818.fifth_4 2)
  have hA : Admissible 28 (positivePrefix 28 5) 3467661 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_28 numeric_digits_28_1 numeric_valid_28_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_28 numeric_digits_28_2 numeric_valid_28_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_28 numeric_digits_28_1
    (U₀ := 14) (J₀ := 15) (P := 15) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_28_1
  · intro q v u j hc' ht; exact Or.inl (scover_28_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_28

end A369819
