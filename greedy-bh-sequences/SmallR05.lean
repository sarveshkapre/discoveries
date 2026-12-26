module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (q + v + u + j) ≤ (5)
  · by_cases h1 : (q + v) ≤ (0)
    · by_cases h2 : (q + v + j) ≤ (2)
      · by_cases h3 : (q + v + u) ≤ (3)
        · by_cases h4 : (u + j) ≥ (1)
          · refine ⟨-1,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h5 : (j) ≤ (2)
      · by_cases h6 : (q + u) ≥ (1)
        · by_cases h7 : (q + v + u) ≥ (2)
          · by_cases h8 : (v + j) ≤ (3)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨-1,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h9 : (q + u + j) ≤ (8)
    · by_cases h10 : (v + j) ≥ (2)
      · by_cases h11 : (q + u) ≤ (5)
        · by_cases h12 : (v + u) ≥ (1)
          · by_cases h13 : (q + j) ≤ (6)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h14 : (q + v) ≤ (3)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (q + v) ≤ (3)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,2,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (q + j) ≤ (6)
  · by_cases h1 : (u + j) ≥ (1)
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≥ (1)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨-1,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 2)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_4 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (u + j) ≥ (7)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (4)
    · by_cases h2 : (u + j) ≤ (4)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + u + j) ≥ (3)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_5 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_6 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (v + u + j) ≥ (4)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_1_7 (q v u j : ℤ)
    (qb : 3 ≤ q ∧ q ≤ 3)
    (vb : 1 ≤ v ∧ v ≤ 1)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  by_cases h0 : (v + u + j) ≥ (4)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

theorem scover_5_1 (q v u j : ℤ)
    (hc : CanonicalBlock 5 3 3 1 1 5 2 3 q v u j)
    : HasCarry 5 6 3 (-3) 3 1 1 5 1 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_5_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_5_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_5_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_5_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_5_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_5_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_5_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_5_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  by_cases h0 : (u + j) ≥ (7)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (4)
    · by_cases h2 : (v + j) ≥ (2)
      · by_cases h3 : (v + u) ≥ (1)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_1 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  by_cases h0 : (u + j) ≥ (7)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (4)
    · by_cases h2 : (v + j) ≥ (2)
      · by_cases h3 : (q + u) ≤ (4)
        · by_cases h4 : (v + u) ≥ (1)
          · by_cases h5 : (q + j) ≤ (5)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h6 : (q + v + j) ≤ (3)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h7 : (j) ≤ (1)
      · by_cases h8 : (q + v + u) ≥ (2)
        · refine ⟨1,0,0,-1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_2 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  by_cases h0 : (q + u + j) ≤ (7)
  · by_cases h1 : (v + u + j) ≥ (4)
    · by_cases h2 : (q + j) ≤ (5)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (2)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (u) ≥ (3)
    · refine ⟨0,1,1,1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 2)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_4 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 5 ≤ u ∧ u ≤ 5)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_5 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 5)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  by_cases h0 : (u + j) ≥ (1)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_5_0_6 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 3 ≤ v ∧ v ≤ 3)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_5_0 (q v u j : ℤ)
    (hc : CanonicalBlock 5 3 3 1 1 5 2 3 q v u j)
    (ht : TailBelow q v u j 1 2 4 0)
    : HasCarry 5 6 3 (-3) 3 1 1 5 2 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_5_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_5_0_3 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_5_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_5_0_6 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact sbox_5_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact sbox_5_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_5_0_2 q v u j (by omega) (by omega) (by omega) (by omega)
  · omega

private theorem numeric_radix_5 : Radices 5 6 31 108 366 3 (-3) 3 1 1 5 := by
  constructor <;> decide

private theorem numeric_digits_5_1 : Digits 6 31 108 366 1 2 4 0 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_5_1 : ValidFixed 5 1 6 3 (-3) 3 1 1 5 2 1 2 4 0 := by decide

private theorem numeric_digits_5_2 : Digits 6 31 108 366 0 0 3 4 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_5_2 : ValidFixed 5 2 6 3 (-3) 3 1 1 5 5 0 0 3 4 := by decide

theorem exact_small_5 : g 5 6 = 926 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 5 6 = [0,1,6,31,108,366] from A369818.small_5)
  have hA : Admissible 5 (positivePrefix 5 5) 926 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_5 numeric_digits_5_1 numeric_valid_5_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_5 numeric_digits_5_2 numeric_valid_5_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_5 numeric_digits_5_1
    (U₀ := 2) (J₀ := 3) (P := 2) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_5_1
  · intro q v u j hc' ht; exact Or.inl (scover_5_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_5

end A369819
