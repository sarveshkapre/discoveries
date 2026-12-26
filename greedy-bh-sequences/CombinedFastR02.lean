module

public import CanonicalBlock
public import LowerR02

@[expose] public section

namespace A369819

set_option maxHeartbeats 3000000 in
theorem covered_2_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (hc : CanonicalBlock (30*n + 2) (15*n + 1) (20*n + 1) (5*n + 1) (5*n) (5*n + 1) (15*n + 1) (15*n + 2) q v u j)
    : HasCarry (30*n + 2) (30*n + 3) (15*n + 1) (15*n + 2) (20*n + 1) (5*n + 1) (5*n) (5*n + 1) (16*n) q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_2_1_0 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_2_1_1 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact box_2_1_2 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · exact box_2_1_3 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_2_1_4 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_2_1_5 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · exact box_2_1_6 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · exact box_2_1_7 n q v u j hn (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 3000000 in
theorem covered_2_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (hc : CanonicalBlock (30*n + 2) (15*n + 1) (20*n + 1) (5*n + 1) (5*n) (5*n + 1) (15*n + 1) (15*n + 2) q v u j)
    (ht : TailBelow q v u j (6*n) (n + 1) (7*n) (23*n + 3))
    : HasCarry (30*n + 2) (30*n + 3) (15*n + 1) (15*n + 2) (20*n + 1) (5*n + 1) (5*n) (5*n + 1) (16*n + 1) q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_2_0_0 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_2_0_4 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact box_2_0_6 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · exact box_2_0_7 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact box_2_0_1 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact box_2_0_5 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · exact box_2_0_2 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · exact box_2_0_3 n q v u j hn (by omega) (by omega) (by omega) (by omega)

end A369819
