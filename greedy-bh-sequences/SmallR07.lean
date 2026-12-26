module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (u + j) ≥ (9)
  · by_cases h1 : (q + v) ≤ (4)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + j) ≥ (10)
      · by_cases h3 : (q + u) ≤ (6)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h4 : (v + u) ≥ (7)
        · by_cases h5 : (q + j) ≤ (9)
          · by_cases h6 : (v + u + j) ≥ (12)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h7 : (q + v + u) ≤ (4)
    · by_cases h8 : (v + u + j) ≥ (5)
      · by_cases h9 : (q + j) ≤ (8)
        · by_cases h10 : (v + u) ≥ (1)
          · by_cases h11 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h12 : (q + v + u) ≥ (2)
        · by_cases h13 : (j) ≤ (3)
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
    · by_cases h14 : (v + u + j) ≥ (5)
      · by_cases h15 : (q + u) ≤ (7)
        · by_cases h16 : (q + j) ≤ (8)
          · by_cases h17 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h18 : (v + j) ≤ (5)
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (q + v + u) ≥ (8)
  · refine ⟨1,0,1,-1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (q + j) ≤ (8)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 3)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_4 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (u + j) ≥ (9)
  · by_cases h1 : (q + v) ≤ (4)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + u) ≥ (7)
      · by_cases h3 : (q + j) ≤ (9)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (q + u + j) ≥ (8)
    · by_cases h5 : (v + j) ≤ (5)
      · by_cases h6 : (v + u) ≤ (6)
        · refine ⟨1,-1,1,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_5 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_6 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (q + j) ≤ (8)
  · by_cases h1 : (v + u + j) ≥ (5)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_1_7 (q v u j : ℤ)
    (qb : 4 ≤ q ∧ q ≤ 4)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  by_cases h0 : (q + j) ≤ (8)
  · by_cases h1 : (v + u + j) ≥ (5)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

theorem scover_7_1 (q v u j : ℤ)
    (hc : CanonicalBlock 7 4 4 2 1 7 3 4 q v u j)
    : HasCarry 7 8 4 (-4) 4 2 1 7 2 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_7_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_7_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_7_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_7_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_7_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_7_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_7_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_7_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (u + j) ≥ (9)
  · by_cases h1 : (q + v) ≤ (3)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (u) ≥ (4)
      · refine ⟨0,1,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h3 : (v + u + j) ≥ (5)
    · by_cases h4 : (v + j) ≥ (2)
      · by_cases h5 : (q + u) ≤ (6)
        · by_cases h6 : (v + u) ≥ (1)
          · by_cases h7 : (q + j) ≤ (7)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h8 : (q + v + u) ≥ (8)
          · by_cases h9 : (v + j) ≤ (4)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h10 : (q + v + u) ≥ (2)
      · by_cases h11 : (j) ≤ (2)
        · refine ⟨1,0,0,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h12 : (v + u + j) ≥ (2)
        · by_cases h13 : (q) ≤ (0)
          · refine ⟨-1,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_1 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 6)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (u + j) ≥ (9)
  · by_cases h1 : (q + v) ≤ (3)
    · refine ⟨0,0,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + u) ≥ (7)
      · by_cases h3 : (q + j) ≤ (8)
        · by_cases h4 : (v + u + j) ≥ (12)
          · refine ⟨0,1,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h5 : (v + u + j) ≥ (5)
    · by_cases h6 : (q + u) ≤ (6)
      · by_cases h7 : (q + j) ≤ (7)
        · by_cases h8 : (v + u) ≥ (1)
          · by_cases h9 : (v + j) ≥ (2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h10 : (q + v + u) ≥ (8)
        · by_cases h11 : (v + j) ≤ (4)
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h12 : (q + v + j) ≤ (4)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h13 : (j) ≤ (2)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_2 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (q + j) ≤ (7)
  · by_cases h1 : (v + u + j) ≥ (5)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_3 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 6)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (q + u + j) ≤ (10)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,1,1,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 3)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (q + v) ≤ (3)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,2,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 7 ≤ u ∧ u ≤ 7)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 0 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  by_cases h0 : (q + j) ≤ (7)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_7_0_7 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 4 ≤ v ∧ v ≤ 4)
    (ub : 3 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 3)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_7_0 (q v u j : ℤ)
    (hc : CanonicalBlock 7 4 4 2 1 7 3 4 q v u j)
    (ht : TailBelow q v u j 2 3 4 7)
    : HasCarry 7 8 4 (-4) 4 2 1 7 3 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_7_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_7_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_7_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_7_0_7 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_7_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_7_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_7_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_7_0_3 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_7 : Radices 7 8 57 256 1153 4 (-4) 4 2 1 7 := by
  constructor <;> decide

private theorem numeric_digits_7_1 : Digits 8 57 256 1153 2 3 4 7 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_7_1 : ValidFixed 7 1 8 4 (-4) 4 2 1 7 3 2 3 4 7 := by decide

private theorem numeric_digits_7_2 : Digits 8 57 256 1153 1 0 4 3 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_7_2 : ValidFixed 7 2 8 4 (-4) 4 2 1 7 7 1 0 4 3 := by decide

theorem exact_small_7 : g 7 6 = 4181 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 7 6 = [0,1,8,57,256,1153] from A369818.small_7)
  have hA : Admissible 7 (positivePrefix 7 5) 4181 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_7 numeric_digits_7_1 numeric_valid_7_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_7 numeric_digits_7_2 numeric_valid_7_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_7 numeric_digits_7_1
    (U₀ := 3) (J₀ := 4) (P := 3) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_7_1
  · intro q v u j hc' ht; exact Or.inl (scover_7_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_7

end A369819
