module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 17)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (51)
  · by_cases h1 : (q + u) ≥ (24)
    · by_cases h2 : (q + u + j) ≥ (48)
      · by_cases h3 : (q + v + u) ≥ (27)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (v + u) ≤ (20)
          · refine ⟨1,-1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h5 : (u + j) ≤ (41)
        · by_cases h6 : (j) ≤ (22)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h7 : (v + u) ≤ (22)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (q + v) ≤ (13)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + j) ≥ (30)
                · by_cases h10 : (q) ≤ (13)
                  · refine ⟨0,1,0,2,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · omega
        · by_cases h11 : (v + u) ≥ (27)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + u + j) ≤ (45)
      · by_cases h13 : (v + u) ≤ (22)
        · by_cases h14 : (u + j) ≤ (41)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h15 : (q + v) ≤ (13)
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h16 : (q) ≤ (13)
          · by_cases h17 : (v + j) ≥ (30)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h18 : (v + u + j) ≥ (42)
    · by_cases h19 : (q + v) ≤ (13)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h20 : (q + v + u) ≥ (28)
        · by_cases h21 : (q + v + j) ≥ (18)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h22 : (v + j) ≥ (30)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h23 : (v + u) ≤ (22)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h24 : (q + v + u + j) ≥ (24)
      · by_cases h25 : (q + v + j) ≥ (19)
        · by_cases h26 : (v + u) ≤ (22)
          · by_cases h27 : (q + j) ≥ (15)
            · by_cases h28 : (q + u + j) ≥ (20)
              · by_cases h29 : (u) ≤ (18)
                · by_cases h30 : (q + v + u) ≥ (1)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h31 : (q + v) ≥ (9)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h32 : (u + j) ≤ (13)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h33 : (q + u) ≤ (26)
              · by_cases h34 : (v + u + j) ≥ (15)
                · by_cases h35 : (q) ≤ (13)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h36 : (v + u + j) ≤ (18)
                    · by_cases h37 : (v + j) ≤ (12)
                      · refine ⟨1,0,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h38 : (q + v) ≥ (23)
                      · refine ⟨1,2,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h39 : (v + j) ≤ (12)
                  · refine ⟨1,0,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h40 : (q + v) ≥ (9)
            · by_cases h41 : (q + v + u + j) ≥ (37)
              · by_cases h42 : (q + v + u) ≥ (28)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h43 : (q + u) ≤ (26)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h44 : (u + j) ≥ (29)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h45 : (q + u) ≤ (26)
          · by_cases h46 : (v + u + j) ≥ (15)
            · by_cases h47 : (q) ≤ (13)
              · by_cases h48 : (q + u + j) ≤ (40)
                · by_cases h49 : (v + j) ≥ (2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h50 : (v) ≤ (2)
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h51 : (j) ≤ (9)
            · by_cases h52 : (v + j) ≤ (12)
              · by_cases h53 : (q + v + u) ≥ (28)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h54 : (v + u) ≤ (21)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h55 : (q + v) ≥ (9)
                · by_cases h56 : (q + v + j) ≥ (18)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h57 : (v + u) ≥ (29)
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
      · by_cases h58 : (j) ≤ (8)
        · by_cases h59 : (v + j) ≤ (12)
          · by_cases h60 : (u + j) ≤ (14)
            · by_cases h61 : (v + u + j) ≤ (18)
              · by_cases h62 : (q + v + u) ≥ (2)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h63 : (q + v + j) ≤ (14)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h64 : (v + u + j) ≥ (15)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h65 : (q + j) ≤ (11)
              · by_cases h66 : (q + u + j) ≤ (11)
                · refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h67 : (q + v + u) ≤ (13)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h68 : (q + v + j) ≥ (18)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h69 : (q + v + u) ≤ (13)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h70 : (q + v + j) ≥ (18)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
        · by_cases h71 : (u) ≤ (13)
          · by_cases h72 : (q + u) ≤ (13)
            · by_cases h73 : (v + u) ≤ (13)
              · by_cases h74 : (q + v + u) ≤ (13)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h75 : (v + u + j) ≥ (15)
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
theorem sbox_27_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 17)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 27 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (q + v + u) ≥ (28)
  · by_cases h1 : (v + j) ≤ (12)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (18)
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,0,1,?_⟩
        unfold CarryBudget mass
        omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 17)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (50)
  · by_cases h1 : (v + u + j) ≤ (45)
    · by_cases h2 : (v + u) ≤ (22)
      · by_cases h3 : (v + j) ≤ (40)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,1,-1,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v) ≥ (23)
      · by_cases h5 : (q + v + j) ≥ (45)
        · refine ⟨1,2,-1,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h6 : (q + j) ≤ (27)
    · by_cases h7 : (q) ≤ (13)
      · by_cases h8 : (u + j) ≥ (1)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h9 : (q + v + j) ≥ (18)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h10 : (q + v + u + j) ≥ (37)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h11 : (u) ≤ (5)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + u + j) ≤ (45)
      · by_cases h13 : (v + j) ≤ (40)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,2,-1,2,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 17)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (37)
  · by_cases h1 : (q + v + u) ≥ (28)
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
theorem sbox_27_1_4 (q v u j : ℤ)
    (qb : 18 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (q + u + j) ≥ (68)
  · refine ⟨1,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (33)
    · by_cases h2 : (u) ≥ (6)
      · by_cases h3 : (v + u) ≥ (9)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,-1,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + u + j) ≥ (41)
      · by_cases h5 : (v + u) ≥ (11)
        · by_cases h6 : (v + j) ≥ (1)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (v + j) ≤ (12)
        · by_cases h8 : (v + u) ≤ (21)
          · by_cases h9 : (q + u + j) ≥ (22)
            · by_cases h10 : (v) ≤ (2)
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_5 (q v u j : ℤ)
    (qb : 18 ≤ q ∧ q ≤ 18)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 27 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_6 (q v u j : ℤ)
    (qb : 18 ≤ q ∧ q ≤ 18)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_1_7 (q v u j : ℤ)
    (qb : 18 ≤ q ∧ q ≤ 18)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 22)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_27_1 (q v u j : ℤ)
    (hc : CanonicalBlock 27 14 18 4 5 23 13 14 q v u j)
    : HasCarry 27 28 14 (-14) 18 4 5 23 13 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_27_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_27_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_27_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_27_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_27_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_27_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_27_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_27_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 0 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  by_cases h0 : (v + u + j) ≥ (56)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (42)
    · by_cases h2 : (q + v) ≤ (12)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (u) ≥ (14)
        · by_cases h4 : (v + u) ≥ (27)
          · by_cases h5 : (q + j) ≤ (27)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h6 : (v + j) ≥ (30)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h7 : (v + j) ≥ (30)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h8 : (v + u + j) ≥ (15)
      · by_cases h9 : (q + u + j) ≤ (39)
        · by_cases h10 : (q + u) ≤ (25)
          · by_cases h11 : (q + j) ≤ (26)
            · by_cases h12 : (v + j) ≥ (2)
              · by_cases h13 : (v + u) ≥ (1)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h14 : (q + v + u) ≥ (1)
              · by_cases h15 : (v + j) ≤ (39)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,2,-1,2,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h16 : (v + j) ≤ (11)
            · by_cases h17 : (j) ≤ (8)
              · by_cases h18 : (q + v + u) ≥ (28)
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h19 : (q + v) ≥ (9)
              · by_cases h20 : (q + j) ≤ (11)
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
      · by_cases h21 : (j) ≤ (7)
        · by_cases h22 : (v + j) ≤ (11)
          · by_cases h23 : (q + v + u) ≥ (2)
            · by_cases h24 : (u + j) ≤ (13)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h25 : (q + u + j) ≤ (10)
            · refine ⟨0,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_1 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 26)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  by_cases h0 : (u + j) ≥ (29)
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
      · by_cases h5 : (q + u) ≤ (25)
        · by_cases h6 : (q + j) ≤ (26)
          · by_cases h7 : (v + u + j) ≥ (15)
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
theorem sbox_27_0_2 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 0 ≤ u ∧ u ≤ 21)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  by_cases h0 : (u + j) ≥ (29)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (15)
    · by_cases h2 : (q + j) ≤ (26)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (11)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_3 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 6 ≤ v ∧ v ≤ 6)
    (ub : 22 ≤ u ∧ u ≤ 22)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 13)
    (ub : 27 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  by_cases h0 : (v + j) ≤ (11)
  · by_cases h1 : (q + v + u) ≥ (28)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,2,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 5)
    (ub : 27 ≤ u ∧ u ≤ 27)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 0 ≤ u ∧ u ≤ 12)
    (jb : 0 ≤ j ∧ j ≤ 27)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  by_cases h0 : (q + j) ≤ (26)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (28)
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_27_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 14 ≤ v ∧ v ≤ 14)
    (ub : 13 ≤ u ∧ u ≤ 13)
    (jb : 0 ≤ j ∧ j ≤ 13)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_27_0 (q v u j : ℤ)
    (hc : CanonicalBlock 27 14 18 4 5 23 13 14 q v u j)
    (ht : TailBelow q v u j 4 6 22 6)
    : HasCarry 27 28 14 (-14) 18 4 5 23 14 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_27_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_27_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_27_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_27_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_27_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_27_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_27_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_27_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_27 : Radices 27 28 757 10976 200759 14 (-14) 18 4 5 23 := by
  constructor <;> decide

private theorem numeric_digits_27_1 : Digits 28 757 10976 200759 4 6 22 6 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_27_1 : ValidFixed 27 1 28 14 (-14) 18 4 5 23 14 4 6 22 6 := by decide

private theorem numeric_digits_27_2 : Digits 28 757 10976 200759 8 13 17 11 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_27_2 : ValidFixed 27 2 28 14 (-14) 18 4 5 23 28 8 13 17 11 := by decide

theorem exact_small_27 : g 27 6 = 2859694 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 27 6 = [0,1,28,757,10976,200759] from A369818.fifth_3 2)
  have hA : Admissible 27 (positivePrefix 27 5) 2859694 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_27 numeric_digits_27_1 numeric_valid_27_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_27 numeric_digits_27_2 numeric_valid_27_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_27 numeric_digits_27_1
    (U₀ := 13) (J₀ := 14) (P := 14) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_27_1
  · intro q v u j hc' ht; exact Or.inl (scover_27_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_27

end A369819
