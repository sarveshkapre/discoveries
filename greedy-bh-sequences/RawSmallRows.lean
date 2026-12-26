module

public import RawSmall

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_1_1 : RawReject 1 1 6 2 3 4 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_1_2 : RawReject 1 2 6 2 3 4 5 := by decide

theorem exact_small_1 : g 1 6 = 6 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights A369818.small_1
  have hA : Admissible 1 (positivePrefix 1 5) 6 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · exact raw_reject_sound (by decide) raw_1_1 hp hn he
    · exact raw_reject_sound (by decide) raw_1_2 hp hn he
  apply minimum_from_raw (by decide) hA
  intro y hyl hyu
  have hy : 5 < y := by omega
  omega

#print axioms A369819.exact_small_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_2_1 : RawReject 2 1 30 3 7 12 20 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_2_2 : RawReject 2 2 30 3 7 12 20 := by decide

theorem exact_small_2 : g 2 6 = 30 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights A369818.small_2
  have hA : Admissible 2 (positivePrefix 2 5) 30 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · exact raw_reject_sound (by decide) raw_2_1 hp hn he
    · exact raw_reject_sound (by decide) raw_2_2 hp hn he
  apply minimum_from_raw (by decide) hA
  have ha' : g 2 2 = 3 := by exact_mod_cast ha
  have hc' : g 2 3 = 7 := by exact_mod_cast hc
  have hd' : g 2 4 = 12 := by exact_mod_cast hd
  have hG' : g 2 5 = 20 := by exact_mod_cast hG
  intro y hyl hyu
  have hy : 20 < y := by omega
  interval_cases y
  · refine ⟨1,![0,0,0,2,0],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,1,0,0,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,0,2,0],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,0,2,0],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,1,0,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,1,0,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,0,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (2:ℕ))]

#print axioms A369819.exact_small_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_3_1 : RawReject 3 1 124 4 13 32 71 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem raw_3_2 : RawReject 3 2 124 4 13 32 71 := by decide

theorem exact_small_3 : g 3 6 = 124 := by
  obtain ⟨ha,hc,hd,hG⟩ := literal_weights A369818.small_3
  have hA : Admissible 3 (positivePrefix 3 5) 124 := by
    apply fixed_admissible (by decide) (by omega) ha hc hd hG (by decide)
    rintro s (rfl | rfl) P N K L M hp hn he
    · exact raw_reject_sound (by decide) raw_3_1 hp hn he
    · exact raw_reject_sound (by decide) raw_3_2 hp hn he
  apply minimum_from_raw (by decide) hA
  have ha' : g 3 2 = 4 := by exact_mod_cast ha
  have hc' : g 3 3 = 13 := by exact_mod_cast hc
  have hd' : g 3 4 = 32 := by exact_mod_cast hd
  have hG' : g 3 5 = 71 := by exact_mod_cast hG
  intro y hyl hyu
  have hy : 71 < y := by omega
  interval_cases y
  · refine ⟨1,![0,0,1,2,0],![1,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,2,0],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,0,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,2,0],![2,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,0,1],![0,2,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,0,2,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,0,0,2,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![0,1,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,0,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,1,1],![0,0,2,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![1,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![0,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,0,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![1,0,1,0,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,1,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,1,0,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![0,2,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![1,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![1,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,2,0,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![2,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,2,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,3,0],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,0,1,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![1,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![1,0,0,1,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![2,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,1,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![1,0,0,1,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,1,1],![2,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,1,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,1,1],![0,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,1,1],![0,2,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![1,0,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,0,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,1,1],![1,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,1,1],![0,1,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,0,2],![1,0,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,1,1],![2,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,1,1],![1,0,0,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,0,2],![0,0,2,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![1,0,0,0,2],![0,0,2,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,2,1],![0,1,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,0,2],![0,1,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,1,0,0,2],![0,0,2,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,2,1],![1,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,0,2,1],![0,0,1,0,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]
  · refine ⟨1,![0,0,1,0,2],![0,0,0,1,0],?_⟩
    norm_num [CountsCollision,Fin.sum_univ_succ,ha',hc',hd',hG',g_one (by decide : 1 ≤ (3:ℕ))]

#print axioms A369819.exact_small_3

end A369819
