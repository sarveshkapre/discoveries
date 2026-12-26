module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  by_cases h0 : (u + j) ≥ (6)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (4)
    · by_cases h2 : (v + u) ≥ (1)
      · by_cases h3 : (v + j) ≥ (2)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v + j) ≥ (2)
      · by_cases h5 : (q + v) ≥ (1)
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨-1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h6 : (q + u) ≤ (3)
        · by_cases h7 : (q + v + u) ≤ (3)
          · by_cases h8 : (u + j) ≥ (1)
            · refine ⟨-1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_1 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_2 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 1)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_4 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  by_cases h0 : (u + j) ≤ (3)
  · by_cases h1 : (u) ≤ (2)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v) ≤ (2)
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h3 : (v + u) ≥ (2)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,-1,1,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_5 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_6 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ (-1))
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_1_7 (q v u j : ℤ)
    (qb : 2 ≤ q ∧ q ≤ 2)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_4_1 (q v u j : ℤ)
    (hc : CanonicalBlock 4 2 2 2 0 1 2 3 q v u j)
    : HasCarry 4 5 2 3 2 2 0 1 1 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_4_1_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_4_1_1 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_4_1_2 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_4_1_3 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_4_1_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_4_1_5 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_4_1_6 q v u j (by omega) (by omega) (by omega) (by omega)
    · exact sbox_4_1_7 q v u j (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_0 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 0 ≤ u ∧ u ≤ 3)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  by_cases h0 : (u + j) ≥ (6)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (4)
    · by_cases h2 : (v + u) ≥ (1)
      · by_cases h3 : (v + j) ≥ (2)
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v) ≤ (0)
      · by_cases h5 : (q + u) ≤ (2)
        · by_cases h6 : (q + j) ≤ (2)
          · by_cases h7 : (u + j) ≥ (1)
            · refine ⟨-1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h8 : (u) ≤ (1)
        · by_cases h9 : (q + v + j) ≥ (2)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_1 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 0 ≤ u ∧ u ≤ 0)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  by_cases h0 : (j) ≥ (2)
  · refine ⟨0,0,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_2 (q v u j : ℤ)
    (qb : 1 ≤ q ∧ q ≤ 1)
    (vb : 0 ≤ v ∧ v ≤ 0)
    (ub : 1 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 1)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨0,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_3 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 0 ≤ v ∧ v ≤ 1)
    (ub : 4 ≤ u ∧ u ≤ 4)
    (jb : 0 ≤ j ∧ j ≤ 0)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_4 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 0 ≤ u ∧ u ≤ 1)
    (jb : 0 ≤ j ∧ j ≤ 4)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨0,1,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem sbox_4_0_5 (q v u j : ℤ)
    (qb : 0 ≤ q ∧ q ≤ 0)
    (vb : 2 ≤ v ∧ v ≤ 2)
    (ub : 2 ≤ u ∧ u ≤ 2)
    (jb : 0 ≤ j ∧ j ≤ 2)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

theorem scover_4_0 (q v u j : ℤ)
    (hc : CanonicalBlock 4 2 2 2 0 1 2 3 q v u j)
    (ht : TailBelow q v u j 1 0 1 2)
    : HasCarry 4 5 2 3 2 2 0 1 2 q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact sbox_4_0_0 q v u j (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact sbox_4_0_3 q v u j (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact sbox_4_0_4 q v u j (by omega) (by omega) (by omega) (by omega)
      · exact sbox_4_0_5 q v u j (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · omega
    · have hj' := hur hu'
      omega
  · exact sbox_4_0_1 q v u j (by omega) (by omega) (by omega) (by omega)
  · exact sbox_4_0_2 q v u j (by omega) (by omega) (by omega) (by omega)

private theorem numeric_radix_4 : Radices 4 5 21 55 153 2 3 2 2 0 1 := by
  constructor <;> decide

private theorem numeric_digits_4_1 : Digits 5 21 55 153 1 0 1 2 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_4_1 : ValidFixed 4 1 5 2 3 2 2 0 1 2 1 0 1 2 := by decide

private theorem numeric_digits_4_2 : Digits 5 21 55 153 2 0 2 4 := by
  constructor <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem numeric_valid_4_2 : ValidFixed 4 2 5 2 3 2 2 0 1 4 2 0 2 4 := by decide

theorem exact_small_4 : g 4 6 = 368 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights (show A369818.greedy 4 6 = [0,1,5,21,55,153] from A369818.small_4)
  have hA : Admissible 4 (positivePrefix 4 5) 368 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · apply excludes_fixed (by decide) numeric_radix_4 numeric_digits_4_1 numeric_valid_4_1 hp hn
      norm_num at he ⊢
      exact he
    · apply excludes_fixed (by decide) numeric_radix_4 numeric_digits_4_2 numeric_valid_4_2 hp hn
      norm_num at he ⊢
      exact he
  apply minimum_from_small_covers (by decide) ha hc hd hG numeric_radix_4 numeric_digits_4_1
    (U₀ := 2) (J₀ := 3) (P := 2) (by decide) (by decide) (by decide) hA
    (fun _ _ _ _ => False) scover_4_1
  · intro q v u j hc' ht; exact Or.inl (scover_4_0 q v u j hc' ht)
  · intro _ _ _ _ _ impossible _; exact impossible.elim

#print axioms A369819.exact_small_4

end A369819
