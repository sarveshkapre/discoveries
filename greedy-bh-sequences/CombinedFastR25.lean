module

public import CanonicalBlock
public import LowerR25

@[expose] public section

namespace A369819

set_option maxHeartbeats 3000000 in
theorem covered_25_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (hc : CanonicalBlock (30*n + 25) (15*n + 13) (20*n + 16) (5*n + 5) (5*n + 4) (25*n + 22) (15*n + 12) (15*n + 13) q v u j)
    : HasCarry (30*n + 25) (30*n + 26) (15*n + 13) (-15*n - 13) (20*n + 16) (5*n + 5) (5*n + 4) (25*n + 22) (16*n + 12) q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases lt_or_eq_of_le hq.2 with hq' | hq'
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_25_1_0 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_25_1_1 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact box_25_1_2 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · exact box_25_1_3 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · rcases hqr hq' with hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_25_1_4 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_25_1_5 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · exact box_25_1_6 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · exact box_25_1_7 n q v u j hn (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 3000000 in
theorem covered_25_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (hc : CanonicalBlock (30*n + 25) (15*n + 13) (20*n + 16) (5*n + 5) (5*n + 4) (25*n + 22) (15*n + 12) (15*n + 13) q v u j)
    (ht : TailBelow q v u j (6*n + 5) (n + 1) (23*n + 19) (7*n + 7))
    : HasCarry (30*n + 25) (30*n + 26) (15*n + 13) (-15*n - 13) (20*n + 16) (5*n + 5) (5*n + 4) (25*n + 22) (16*n + 13) q v u j := by
  rcases hc with ⟨hq,hv,hu,hj,hur,hvr,hqr⟩
  rcases ht with hq' | ⟨hq',hv' | ⟨hv',hu' | ⟨hu',hj'⟩⟩⟩
  · rcases lt_or_eq_of_le hv.2 with hv' | hv'
    · rcases lt_or_eq_of_le hu.2 with hu' | hu'
      · exact box_25_0_0 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · have hj' := hur hu'
        exact box_25_0_4 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · rcases hvr hv' with hu' | ⟨hu',hj'⟩
      · exact box_25_0_6 n q v u j hn (by omega) (by omega) (by omega) (by omega)
      · exact box_25_0_7 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_eq_of_le hu.2 with hu' | hu'
    · exact box_25_0_1 n q v u j hn (by omega) (by omega) (by omega) (by omega)
    · have hj' := hur hu'
      exact box_25_0_5 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · exact box_25_0_2 n q v u j hn (by omega) (by omega) (by omega) (by omega)
  · exact box_25_0_3 n q v u j hn (by omega) (by omega) (by omega) (by omega)

end A369819
