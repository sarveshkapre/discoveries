module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  by_cases h0 : (v + u + j) ≥ (15)
  · by_cases h1 : (q + v) ≤ (5)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (5)
      · by_cases h3 : (v + u) ≥ (9)
        · by_cases h4 : (q + j) ≤ (11)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + u) ≥ (9)
            · by_cases h6 : (q + u + j) ≥ (18)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h7 : (q + u) ≤ (8)
          · by_cases h8 : (v + j) ≥ (12)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h9 : (q + u + j) ≥ (18)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h10 : (v + u + j) ≤ (16)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h11 : (q + u) ≤ (8)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h12 : (q + u) ≤ (1)
    · by_cases h13 : (v + u + j) ≥ (6)
      · by_cases h14 : (v + u) ≥ (1)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h15 : (v + j) ≤ (4)
      · by_cases h16 : (u + j) ≤ (6)
        · by_cases h17 : (v + u + j) ≤ (7)
          · by_cases h18 : (j) ≤ (3)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h19 : (q + u) ≤ (5)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h20 : (q + u) ≤ (9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h21 : (q + u) ≤ (9)
          · by_cases h22 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h23 : (q + u + j) ≤ (14)
        · by_cases h24 : (q + u) ≤ (9)
          · by_cases h25 : (q + j) ≤ (10)
            · by_cases h26 : (v + u) ≥ (1)
              · by_cases h27 : (v + u + j) ≥ (6)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h28 : (q + v) ≥ (4)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h29 : (v + u) ≤ (8)
          · by_cases h30 : (u) ≤ (7)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  by_cases h0 : (q + u) ≥ (10)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  by_cases h0 : (q + j) ≤ (10)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (6)
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h3 : (v + u + j) ≤ (16)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 5)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_4 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  by_cases h0 : (v + u + j) ≤ (11)
  · by_cases h1 : (v + j) ≤ (4)
    · by_cases h2 : (q + u + j) ≥ (10)
      · by_cases h3 : (v + u) ≤ (7)
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_5 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_6 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_1_7 (q v u j : ℤ)
    (qb : 6 ≤ q ∧ q ≤ 6)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_9_1 (q v u j : ℤ)
    (hc : CanonicalBlock 9 5 6 1 2 8 4 5 q v u j)
    : HasCarry 9 10 5 (-5) 6 1 2 8 3 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_9_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_9_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_9_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_9_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_9_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_9_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_9_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_9_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (u + j) ≥ (11)
  · by_cases h1 : (q + v) ≤ (4)
    · left
      refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (5)
      · left
        refine ⟨0,1,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + j) ≥ (12)
        · left
          refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · left
          refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (v + u + j) ≥ (6)
    · by_cases h5 : (v + j) ≥ (2)
      · by_cases h6 : (q + u) ≤ (8)
        · by_cases h7 : (v + u) ≥ (1)
          · by_cases h8 : (q + j) ≤ (9)
            · left
              refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · left
              refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · left
            refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + u) ≥ (11)
          · left
            refine ⟨0,2,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · left
            refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
      · left
        refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h10 : (j) ≤ (2)
      · by_cases h11 : (q + v + u) ≥ (2)
        · by_cases h12 : (v + j) ≤ (3)
          · by_cases h13 : (q + u) ≥ (1)
            · left
              refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · left
              refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h14 : (q + v) ≥ (4)
            · by_cases h15 : (q + v + j) ≥ (6)
              · left
                refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h16 : (q + u + j) ≤ (2)
                · left
                  refine ⟨0,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · left
                  refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h17 : (q + v + u + j) ≤ (5)
              · left
                refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · left
                refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · left
          refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · left
        refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 8)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (u + j) ≥ (11)
  · left
    refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (5)
    · by_cases h2 : (u + j) ≥ (2)
      · by_cases h3 : (u) ≥ (1)
        · left
          refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · left
          refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · left
        refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v + u) ≤ (4)
      · left
        refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (8)
        · by_cases h6 : (q + j) ≤ (9)
          · by_cases h7 : (v + u + j) ≥ (6)
            · left
              refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · left
              refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
          · left
            refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · left
          refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (q + u + j) ≤ (13)
  · by_cases h1 : (v + u + j) ≥ (6)
    · by_cases h2 : (q + j) ≤ (9)
      · left
        refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · left
        refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (3)
      · left
        refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · left
        refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (v + j) ≥ (12)
    · left
      refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h5 : (v + u) ≤ (7)
      · left
        refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h6 : (j) ≤ (7)
        · left
          refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · right
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 6 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 8)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (q + u + j) ≤ (13)
  · left
    refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · left
    refine ⟨0,1,1,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 4)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (q + v) ≤ (4)
  · left
    refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · left
    refine ⟨0,2,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 9 ≤ u ∧ u ≤ 9)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  left
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  by_cases h0 : (q + j) ≤ (9)
  · by_cases h1 : (u + j) ≥ (1)
    · left
      refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · left
      refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (u + j) ≥ (10)
    · left
      refine ⟨0,1,0,2,?_⟩
      unfold CarryBudget mass
      omega
    · left
      refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_9_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 5 ≤ v ∧ v ≤ 5)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  left
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_9_0 (q v u j : ℤ)
    (hc : CanonicalBlock 9 5 6 1 2 8 4 5 q v u j)
    (ht : TailBelow q v u j 2 3 6 9)
    : HasCarry 9 10 5 (-5) 6 1 2 8 4 q v u j ∨ (q=2 ∧ v=3 ∧ u=5 ∧ j=8) := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_9_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_9_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_9_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_9_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_9_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_9_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_9_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_9_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_9 : Radices 9 10 91 500 3119 5 (-5) 6 1 2 8 := by
  constructor <;> decide

private theorem numeric_digits_9_1 : Digits 10 91 500 3119 2 3 6 9 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_9_1 : ValidFixed 9 1 10 5 (-5) 6 1 2 8 4 2 3 6 9 := by decide

private theorem numeric_digits_9_2 : Digits 10 91 500 3119 5 2 0 2 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_9_2 : ValidFixed 9 2 10 5 (-5) 6 1 2 8 8 5 2 0 2 := by decide

theorem exact_small_9 : g 9 6 = 13818 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 9 6 = [0,1,10,91,500,3119] from A369818.small_9)
  have hA : Admissible 9 (positivePrefix 9 5) 13818 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_9 numeric_digits_9_1 numeric_valid_9_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_9 numeric_digits_9_2 numeric_valid_9_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_9 numeric_digits_9_1
    (U₀ := 4) (J₀ := 5) (P := 4) (by decide) (by decide) (by decide) hA
    (fun q v u j => q=2 ∧ v=3 ∧ u=5 ∧ j=8) scover_9_1
  · exact scover_9_0
  · intro y q v u j hs he
    rcases hs with ⟨rfl,rfl,rfl,rfl⟩
    have hy : y = 13807 := by norm_num at he; omega
    subst y
    refine ⟨2, ![0,0,0,0,9], ![2,0,5,0,0], ?_⟩
    have hc' : g 9 3 = 91 := by exact_mod_cast hc
    have hG' : g 9 5 = 3119 := by exact_mod_cast hG
    norm_num [CountsCollision,Fin.sum_univ_succ,hc',hG',g_one (by decide : 1 ≤ (9:ℕ))]

#print axioms A369819.exact_small_9

end A369819
